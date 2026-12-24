import Sylvanite.Witness.TokDesk.Lift
import Sylvanite.Proof.Math.Protocol.Select
/-! What the checks give in the game. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Tok.Client Function Privacy
variable {α : Type}

noncomputable def law (c : Plain α) : PMF α := M₀.run (Prod.fst <$> serve (σ := Unit) nofun c ())

noncomputable def nonceP (j : ℕ) (t : Tape) : PMF Tape :=
  if (t j).isSome then .pure t else (PMF.uniformOfFintype Nonce).map fun ν => update t j (some ν)
def read (t : Tape) (j : ℕ) : Bytes := (t j).elim [] List.ofFn

/-- The nonce that a step needs, and the step with it. -/
def needs : Option Out → Option ℕ
  | some (.header v) => some (beVal (v.take 8))
  | some (.post _ f ..) => if f < 8 then none else some (f / 8 - 1)
  | _ => none
def wear (ν : Bytes) : Option Out → Option Out
  | some (.header v) => some (.header (written v ν))
  | some (.post u f b n x) => some (if f < 8 then .post u f b n x else .post u (f % 8) (b ++ ν) n x)
  | o => o
def worn (t : Tape) (x : View) : View := (wear (((needs x.1).map (read t)).getD []) x.1, x.2)

noncomputable def tapes : List View → Tape → PMF Tape
  | [], t => .pure t
  | x :: l, t => ((needs x.1).elim (.pure t) (nonceP · t)).bind (tapes l)

theorem law_nonce (j t) (k : Bytes × Tape → Plain α) : law (nonce j t >>= k) = (nonceP j t).bind fun t' => law (k (read t' j, t')) := by
  unfold nonce nonceP
  rcases e : t j with _ | ν
  · simp only [Option.elim_none, bind_map_left, law, serve_bind, serve_coin, map_bind, run_coin_bind, Option.isSome_none,
      Bool.false_eq_true, if_false, PMF.bind_map, read, comp_def, update_self, Option.elim_some]
  · simp only [Option.elim_some, pure_bind, Option.isSome_some, if_true, PMF.pure_bind, read, e]

theorem law_dress (x : View) (t) (k : Option Out × Tape → Plain α) :
    law (dress x.1 t >>= k) = ((needs x.1).elim (.pure t) (nonceP · t)).bind fun t' => law (k ((worn t' x).1, t')) := by
  obtain ⟨_ | o, m⟩ := x
  · simp [dress, needs, worn, wear]
  cases o <;> simp only [dress, needs, worn, wear, Option.elim_none, Option.elim_some, PMF.pure_bind, pure_bind, bind_map_left, law_nonce,
    Option.map_some, Option.getD_some]
  split <;> simp only [Option.elim_none, Option.elim_some, PMF.pure_bind, pure_bind, bind_map_left, law_nonce, Option.map_some, Option.getD_some]

/-- Nonces stay. -/
def Grows (t t' : Tape) : Prop := ∀ j ν, t j = some ν → t' j = some ν

theorem step_grows {o : Option ℕ} {t t'} (h : t' ∈ (o.elim (.pure t) (nonceP · t) : PMF Tape).support) :
    Grows t t' ∧ ∀ j ∈ o, (t' j).isSome := by
  rcases o with _ | j
  · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨fun _ _ => id, nofun⟩
  simp only [Option.elim_some, nonceP] at h
  split at h
  · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨fun _ _ => id, by rintro _ ⟨⟩; assumption⟩
  · obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨fun i _ e => by rwa [update_of_ne (by rintro rfl; simp_all)], by rintro _ ⟨⟩; simp⟩

theorem tapes_grow {l t t'} (h : t' ∈ (tapes l t).support) : Grows t t' ∧ ∀ x ∈ l, ∀ j ∈ needs x.1, (t' j).isSome := by
  induction l generalizing t with
  | nil => cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨fun _ _ => id, nofun⟩
  | cons x l ih =>
    obtain ⟨u, a, b⟩ := (PMF.mem_support_bind_iff ..).1 h
    refine ⟨fun j ν e => (ih b).1 _ _ ((step_grows a).1 _ _ e), List.forall_mem_cons.2 ⟨fun j e => ?_, (ih b).2⟩⟩
    obtain ⟨ν, p⟩ := Option.isSome_iff_exists.1 ((step_grows a).2 j e)
    simp [(ih b).1 _ _ p]

theorem law_all (l t) (g : List View → α) : law ((fun o => g o.1) <$> dressAll l t) = (tapes l t).map fun t' => g (l.map (worn t')) := by
  induction l generalizing t g with
  | nil => simp [dressAll, tapes, law, PMF.pure_map]
  | cons x l ih =>
    simp only [dressAll, tapes, map_bind, Functor.map_map, law_dress, PMF.map_bind]
    refine bind_congr_support _ fun u a => (ih u fun y => g (((worn u x).1, x.2) :: y)).trans ?_
    refine map_congr_support _ fun t' b => congrArg (fun y => g (y :: _)) ?_
    rcases e : needs x.1 with _ | j
    · simp [worn, e]
    · obtain ⟨ν, p⟩ := Option.isSome_iff_exists.1 ((step_grows a).2 j e)
      simp [worn, e, read, p, (tapes_grow b).1 _ _ p]

def Meet (i j : ℕ) (t : Tape) : Prop := ∃ ν, t i = some ν ∧ t j = some ν

/-- Two nonces are equal with probability at most a half. -/
theorem tapes_apart {i j} (ne : i ≠ j) (l) (t : Tape) (h : ¬ Meet i j t) : Pr (tapes l t) (Meet i j) ≤ 1 / 2 := by
  induction l generalizing t with
  | nil => exact (pr_eq_zero fun t' m x => by cases (PMF.mem_support_pure_iff ..).1 m; exact h x).trans_le zero_le
  | cons x l ih =>
    rw [tapes]
    rcases needs x.1 with _ | n
    · simpa using ih t h
    simp only [Option.elim_some, nonceP]
    split
    · simpa using ih t h
    rename_i fresh
    rw [PMF.bind_map]
    by_cases c : ∃ ν, Meet i j (update t n (some ν))
    · obtain ⟨ν₀, a, p, q⟩ := c
      have key : ∀ ν, ∃ b c, update t n (some ν) i = some b ∧ update t n (some ν) j = some c ∧ (b = c → ν = a) := fun ν => by
        by_cases e : i = n
        · subst e; rw [update_of_ne ne.symm] at q; exact ⟨ν, a, by simp, by rwa [update_of_ne ne.symm], id⟩
        by_cases e' : j = n
        · subst e'; rw [update_of_ne ne] at p; exact ⟨a, ν, by rwa [update_of_ne ne], by simp, Eq.symm⟩
        · rw [update_of_ne e] at p; rw [update_of_ne e'] at q; exact (h ⟨a, p, q⟩).elim
      refine (Pr_bind_le_add _ _ _ (· = a) (δ := 1 / 2) (ε := 0) ((Pr_uniform_le_inv _ fun _ _ x y => x.trans y.symm).trans ?_)
        fun ν k => (pr_eq_zero fun t' m ⟨z, x, y⟩ => ?_).le).trans_eq (add_zero _)
      · rw [one_div]; exact ENNReal.inv_le_inv.2 (by
          have : Nontrivial Byte := ⟨0, 1, by decide⟩
          exact_mod_cast Fintype.one_lt_card)
      · obtain ⟨b, c, u, v, w⟩ := key ν
        rw [(tapes_grow m).1 _ _ u] at x; rw [(tapes_grow m).1 _ _ v] at y
        exact k (w ((Option.some.inj x).trans (Option.some.inj y).symm))
    · exact Pr_bind_le _ _ _ fun ν _ => ih _ fun m => c ⟨ν, m⟩

/-! ### Runs in the game -/

/-- The views of a run, with nonces. -/
noncomputable def views (tr : List View) : PMF (List View) := (tapes tr fun _ => none).map fun t => tr.map (worn t)

theorem game_layer {G σ : Type} {RG : G → Type} {κ : ∀ q : G, σ → Game M₀ lists (RG q × σ)} {f : ∀ q, RG q → View}
    (h : ∀ q z, Thin (fun o => f q o.1) (·.2) (κ q z)) {μ l z tr} (e : sym μ (Prod.fst <$> wrap κ (script f l) z) = some tr)
    (T : List View → α) : game (μ L) (Prod.fst <$> wrap κ (T <$> script f l) z) = (views tr).map T := by
  rw [sym_eq] at e
  obtain ⟨⟨_, s⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have := congrArg (fun c => law (T <$> c)) (script_run h l z {} (fun _ => none) e')
  simp only [wrap_map, Functor.map_map] at this
  rw [law_all _ _ T] at this
  rw [views, PMF.map_comp]
  refine Eq.trans ?_ this
  simp only [game, law, wrap_map, Functor.map_map]
  exact congrArg (fun h => M₀.run (Prod.fst <$> serve h _ ())) (funext nofun)

variable {μ : Kind'} {b : Bool} {tr : List View}
theorem game_swapped {l} (e : swapped μ b l = some tr) (T : List View → α) :
    game (μ L) (exchanged lists 600 day b (T <$> script seeSwap l)) = (views tr).map T := game_layer (thin_veil b) e T
theorem game_singled {l} (e : singled μ b l = some tr) (T : List View → α) :
    game (μ L) (single lists 600 day b (T <$> script seePick l)) = (views tr).map T := game_layer (thin_picked b) e T
theorem game_direct {l} (e : direct μ l = some tr) (T : List View → α) : game (μ L) (T <$> script see l) = (views tr).map T := by
  rw [direct, script_direct] at e
  have := game_layer (f := see) (fun q _ => thin_ask q _ () fun _ => ⟨rfl, rfl⟩) e T
  rwa [wrap_map, Functor.map_map, ← Functor.map_map Prod.fst T, ← script_direct] at this

theorem read_len {t : Tape} {j} (h : (t j).isSome) : (read t j).length = 32 := by
  obtain ⟨ν, p⟩ := Option.isSome_iff_exists.1 h; simp [read, p]

theorem mem_views {xs} (h : xs ∈ (views tr).support) : ∃ t : Tape, xs = tr.map (worn t) ∧ ∀ x ∈ tr, ∀ j ∈ needs x.1, (t j).isSome := by
  obtain ⟨t, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨t, rfl, (tapes_grow m).2⟩

theorem sure_of {p : PMF α} {T : α → Bool} (h : ∀ x ∈ p.support, T x = true) : p.map T = .pure true :=
  (map_congr_support _ (g := const _ true) h).trans (PMF.map_const ..)

theorem blank_worn (t x) : blank (worn t x) = blank x := by
  obtain ⟨_ | o, m⟩ := x
  · rfl
  cases o <;> try rfl
  simp only [worn, wear]; split <;> simp [blank]

theorem holds_views {T t} (h : holds T t = true) : ∃ tr, t = some tr ∧ (views tr).map (fun x => T (x.map blank)) = .pure true := by
  obtain ⟨tr, rfl, h'⟩ := (Option.any_eq_true ..).1 h
  refine ⟨tr, rfl, sure_of fun x m => ?_⟩
  obtain ⟨t, rfl, -⟩ := mem_views m
  simpa [comp_def, blank_worn] using h'

theorem written_inj {v v' ν ν'} (a : 72 ≤ v.length) (a' : 72 ≤ v'.length) (l : ν.length = 32) (l' : ν'.length = 32)
    (e : written v ν = written v' ν') : ν = ν' ∧ v.drop 8 = v'.drop 8 := by
  simp only [written, headerOf, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp [length_b64, Token.enc, Token.input, l, l']; omega)
  have e₁ := b64_injective e₁
  simp only [Token.enc, Token.input, List.append_assoc, List.append_cancel_left_eq, List.append_nil] at e₁
  obtain ⟨x, e₁⟩ := List.append_inj e₁ (l.trans l'.symm)
  obtain ⟨y, z⟩ := List.append_inj e₁ (by simp; omega)
  have w := Pub.extText_inj (List.append_cancel_left e₂)
  have s (v : Bytes) : v.drop 8 = (v.drop 8).take 32 ++ ((v.drop 40).take 32 ++ v.drop 72) := by
    rw [show 72 = 40 + 32 from rfl, ← List.drop_drop, List.take_append_drop, show 40 = 8 + 32 from rfl, ← List.drop_drop, List.take_append_drop]
  exact ⟨x, by rw [s v, s v', y, z, w]⟩

theorem apart_wear {o o' ν ν'} (h : apart o o' = true) (l : ν.length = 32) (l' : (needs o').isSome → ν'.length = 32) :
    wear ν o ≠ wear ν' o' := by
  intro e
  rcases o with _ | o <;> rcases o' with _ | o'
  · simp [apart] at h
  · cases o' <;> simp [wear] at e
  · cases o <;> simp [wear] at e
  cases o <;> cases o' <;> simp only [wear, apart, Option.some.injEq, reduceCtorEq, decide_eq_true_eq, ne_eq] at e h <;>
    try first | exact h e | (split at e; all_goals cases e) | skip
  · rename_i u f b n x u' f' b' n' x'
    simp only [needs] at l'
    by_cases c : f < 8 <;> by_cases c' : f' < 8 <;> simp only [c, c', if_true, if_false, Out.post.injEq] at e l' h <;>
      obtain ⟨rfl, e₁, e₂, rfl, rfl⟩ := e <;> have n := congrArg List.length e₂ <;> try rw [List.length_append] at n
    · simp [e₁, e₂] at h
    · have := l' rfl; rcases h with h | h | h; exacts [h (by congr 2; omega), by simp at h, by omega]
    · rcases h with h | h | h; exacts [h (by congr 2; omega), by simp at h, by omega]
    · have := l' rfl; rw [List.length_append] at n; rcases h with h | h | h
      exacts [h (by rw [e₁]), h.2 (List.append_inj_left' e₂ (by omega)), by omega]
  · exact h.2.2 (written_inj h.1 h.2.1 l (l' rfl) (Out.header.inj e)).2

theorem gap_half {p q : PMF Bool} (a : p = .pure true) (b : q true ≤ 1 / 2) : 1 / 2 ≤ gap (p true) (q true) := by
  rw [a, PMF.pure_apply_self]
  exact le_sup_of_le_left ((ENNReal.sub_half one_ne_top).ge.trans (tsub_le_tsub_left b 1))

open _root_.Classical in
theorem of_differ {t t'} (h : differ t t' = true) : ∃ tr tr', t = some tr ∧ t' = some tr' ∧
    ∃ T : List View → Bool, 1 / 2 ≤ gap ((views tr).map T true) ((views tr').map T true) := by
  unfold differ at h
  split at h <;> [skip; cases h]
  rename_i x x' e e'
  rw [Option.bind_eq_some_iff] at e e'
  obtain ⟨tr, rfl, e⟩ := e
  obtain ⟨tr', rfl, e'⟩ := e'
  refine ⟨tr, tr', rfl, rfl, fun l => ∃ ν : Bytes, ν.length = 32 ∧ l.getLast? = some (wear ν x.1, x.2), gap_half (sure_of fun l m => ?_) ?_⟩
  · obtain ⟨t, rfl, p⟩ := mem_views m
    rw [decide_eq_true_eq, List.getLast?_map, e]
    rcases n : needs x.1 with _ | j
    · refine ⟨.replicate 32 0, by simp, ?_⟩
      obtain ⟨_ | o, m⟩ := x
      · rfl
      cases o <;> first | rfl | simp_all [needs, worn, wear]
    · exact ⟨read t j, read_len (p x (List.mem_of_getLast? e) j n), by simp [worn, n]⟩
  · rw [← pr_true_eq, Pr_map]
    refine (pr_eq_zero fun l m y => ?_).trans_le zero_le
    obtain ⟨t, rfl, p⟩ := mem_views m
    obtain ⟨ν, l, y⟩ := of_decide_eq_true y
    rw [List.getLast?_map, e'] at y
    obtain ⟨y, z⟩ := Prod.mk.inj (Option.some.inj y)
    rcases of_decide_eq_true h with h | h
    · refine apart_wear h l (fun s => ?_) y.symm
      obtain ⟨j, s⟩ := Option.isSome_iff_exists.1 s
      simpa [s] using read_len (p x' (List.mem_of_getLast? e') j s)
    · exact h z.symm

open _root_.Classical in
/-- The nonce in a step. -/
noncomputable def inside : View → Option Bytes
  | (some (.header w), _) => if h : ∃ ν : Bytes, ν.length = 32 ∧ ∃ v : Bytes, 72 ≤ v.length ∧ written v ν = w then some h.choose else none
  | (some (.post _ _ b ..), _) => some (b.drop (b.length - 32))
  | _ => none

theorem inside_worn {t : Tape} {x : View} {j} (e : tag x.1 = some j) (p : ∀ j ∈ needs x.1, (t j).isSome) :
    (t j).isSome ∧ inside (worn t x) = some (read t j) := by
  obtain ⟨_ | o, m⟩ := x
  · cases e
  cases o <;> simp only [tag, reduceCtorEq] at e <;> split at e <;> cases e
  · rename_i h
    have s := p _ (if_neg h)
    simp [s, worn, needs, wear, h, inside, read_len s]
  · rename_i v h
    have s := p _ rfl
    have : ∃ ν : Bytes, ν.length = 32 ∧ ∃ v' : Bytes, 72 ≤ v'.length ∧ written v' ν = written v (read t (beVal (v.take 8))) := ⟨_, read_len s, v, h, rfl⟩
    obtain ⟨l, v', a, e⟩ := this.choose_spec
    exact ⟨s, (dif_pos this).trans (congrArg _ (written_inj a h l (read_len s) e).1)⟩

open _root_.Classical in
theorem of_linked {i t t'} (h : linked i t t' = true) : ∃ tr tr', t = some tr ∧ t' = some tr' ∧
    ∃ T : List View → Bool, 1 / 2 ≤ gap ((views tr).map T true) ((views tr').map T true) := by
  simp only [linked] at h
  split at h <;> [skip; cases h]
  rename_i x x' e e'
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e e'
  obtain ⟨tr, rfl, a, ⟨y, p, q⟩, _, ⟨z, r, s⟩, rfl⟩ := e
  obtain ⟨tr', rfl, a', ⟨y', p', q'⟩, c', ⟨z', r', s'⟩, rfl⟩ := e'
  obtain ⟨⟨⟩, ne⟩ := of_decide_eq_true h
  refine ⟨tr, tr', rfl, rfl, fun l => l[i]?.bind inside = l.getLast?.bind inside, gap_half (sure_of fun l m => ?_) ?_⟩
  · obtain ⟨t, rfl, k⟩ := mem_views m
    simp [List.getLast?_map, p, r, (inside_worn q (k _ (List.mem_of_getElem? p))).2, (inside_worn s (k _ (List.mem_of_getLast? r))).2]
  · rw [← pr_true_eq, Pr_map, views, Pr_map]
    refine (Pr_mono _ fun t m k => ?_).trans (tapes_apart ne tr' _ nofun)
    obtain ⟨u, u'⟩ := inside_worn q' ((tapes_grow m).2 _ (List.mem_of_getElem? p'))
    obtain ⟨v, v'⟩ := inside_worn s' ((tapes_grow m).2 _ (List.mem_of_getLast? r'))
    obtain ⟨ν, u⟩ := Option.isSome_iff_exists.1 u
    obtain ⟨ν', v⟩ := Option.isSome_iff_exists.1 v
    simp only [List.getLast?_map, List.getElem?_map, p', r', Option.map_some, Option.bind_some, u', v', read, u, v, Option.elim_some,
      decide_eq_true_eq, Option.some.injEq, List.ofFn_inj] at k
    exact ⟨ν, u, k ▸ v⟩

theorem Thin.calls {β σ} {f : β → View} {st : β → σ} {c} (h : Thin f st c) : Calls c cost 18 := by
  induction h with
  | done => exact .pure ..
  | quiet q k h _ ih => exact ((Calls.call cost q).bind ih).mono (by cases q <;> first | rfl | cases h)
  | start h x j g => exact ((Calls.call (RG := Query.Ans) cost (.start h x j)).map g).mono (show 1 ≤ 18 by decide)
  | go h x g => exact (Calls.call (RG := Query.Ans) cost (.go h x)).map g

theorem calls_script {G : Type} {RG : G → Type} (f : ∀ q, RG q → View) (l) : Calls (script f l) (fun _ => 18) (18 * l.length) := by
  induction l with
  | nil => exact .pure ..
  | cons q l ih => exact ((Calls.call _ q).bind fun _ => ih.map _).mono (by simp [mul_add, add_comm])

theorem loses_of {l} (n : l.length ≤ 100) (h : ∃ tr tr', swapped μ false l = some tr ∧ swapped μ true l = some tr' ∧
    ∃ T : List View → Bool, 1 / 2 ≤ gap ((views tr).map T true) ((views tr').map T true)) : Loses μ := by
  obtain ⟨tr, tr', e, e', T, h⟩ := h
  exact ⟨T <$> script seeSwap l, fun b => ((Calls.wrap (fun q z => (thin_veil b q z).calls) ((calls_script _ l).map T) _).map _).mono (by omega),
    by rwa [game_swapped e, game_swapped e']⟩
theorem loses_of_shape {l} (h : shapeCheck μ l = true) (n : l.length ≤ 100 := by decide +kernel) : Loses μ := loses_of n (of_differ h)
theorem loses_of_link {i l} (h : linkCheck μ i l = true) (n : l.length ≤ 100 := by decide +kernel) : Loses μ := loses_of n (of_linked h)
theorem loses_one {l} (h : oneCheck μ l = true) (n : l.length ≤ 100 := by decide +kernel) : LosesOne μ := by
  obtain ⟨tr, tr', e, e', T, h⟩ := of_differ h
  exact ⟨T <$> script seePick l, fun b => ((Calls.wrap (fun q z => (thin_picked b q z).calls) ((calls_script _ l).map T) _).map _).mono (by omega),
    by rwa [game_singled e, game_singled e']⟩

/-- In the game, the test holds for the answers to these moves, without the bytes of headers and requests. -/
def Sure (μ : Kind') (T : List View → Bool) (l : List (Query lists)) : Prop :=
  game (μ L) ((fun x => T (x.map blank)) <$> script see l) = .pure true
def SureSwap (μ : Kind') (T : List View → Bool) (l : List (Swap lists)) : Prop :=
  ∀ b, game (μ L) (exchanged lists 600 day b ((fun x => T (x.map blank)) <$> script seeSwap l)) = .pure true
def SureOne (μ : Kind') (T : List View → Bool) (l : List (Pick lists)) : Prop :=
  ∀ b, game (μ L) (single lists 600 day b ((fun x => T (x.map blank)) <$> script seePick l)) = .pure true

theorem sure {T l} (h : holds T (direct μ l) = true) : Sure μ T l := by
  obtain ⟨tr, e, h⟩ := holds_views h; exact (game_direct e _).trans h
theorem sure_swap {T l} (h : ∀ b, holds T (swapped μ b l) = true) : SureSwap μ T l := fun b => by
  obtain ⟨tr, e, h⟩ := holds_views (h b); exact (game_swapped e _).trans h
theorem sure_one {T l} (h : ∀ b, holds T (singled μ b l) = true) : SureOne μ T l := fun b => by
  obtain ⟨tr, e, h⟩ := holds_views (h b); exact (game_singled e _).trans h

end Sylvanite.Tok.Desk.Weak
