import Pingo.Game.Engine.Tools
import Pingo.Engine.Proof.Basic
/-! What the engine's functions read, and how the two settings and the two forms of tapes agree. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal

section General
variable {G : Setting} {L : G.Lay} {j : Fin G.T} {v : G.View} {t t' : G.Table}
/-- The tables agree on all that the signer at place `j` reads on the view `v`. -/
structure Sees (L : G.Lay) (j : Fin G.T) (v : G.View) (t t' : G.Table) : Prop where
  draw : ∀ U : Sets G.T G.f, j ∉ U.1 → t.draw v.pid (group L U) = t'.draw v.pid (group L U)
  bits : ∀ U : Sets G.T G.f, j ∉ U.1 → ∀ a ∈ L.atts, t.bits v.pid (group L U) a = t'.bits v.pid (group L U) a
  blind : ∀ U : Sets G.T G.f, j ∉ U.1 → t.blind v.now (group L U) = t'.blind v.now (group L U)
  pad : ∀ r l, t.pad r v.now (pair L j l) = t'.pad r v.now (pair L j l)
  verdict : ∀ l, t.verdict v.now (pair L j l) = t'.verdict v.now (pair L j l)
/-- The drawn values agree at the attempts of the pool. -/
structure SameOn (L : G.Lay) (I I' : G.Inputs) : Prop where
  x : ∀ a ∈ L.atts, I.x a = I'.x a
  μ : ∀ a ∈ L.atts, I.μ a = I'.μ a
  level : I.level = I'.level
  last : I.last = I'.last
theorem pairs_mem {i : ℕ} {y} (h : (Setting.pairs L)[i]? = some y) : y.2 ∈ L.atts := by
  have := List.mem_of_getElem? h
  simp only [Setting.pairs, List.mem_flatMap, List.mem_map] at this
  obtain ⟨q, -, a, ha, rfl⟩ := this
  exact ha
theorem SameOn.claim {I I' : G.Inputs} (h : SameOn L I I') (w : G.Seen) (i : ℕ) : Setting.claim L w I i = Setting.claim L w I' i := by
  induction i with
  | zero =>
    simp only [Setting.claim, batch]
    congr 1
    · funext i
      cases e : (Setting.pairs L)[i]? with
      | none => simp only [h.last]
      | some y => simp only [h.x _ (pairs_mem e), h.μ _ (pairs_mem e)]
    · funext i
      cases e : (Setting.pairs L)[i]? with
      | none => rfl
      | some y => simp only [h.x _ (pairs_mem e), h.μ _ (pairs_mem e)]
    · refine sum_congr rfl fun p _ => sum_congr rfl fun a ha => ?_
      rw [h.x a (List.mem_toFinset.1 ha), h.μ a (List.mem_toFinset.1 ha)]
  | succ i ih => simp only [Setting.claim, ih, h.level]
theorem SameOn.term {I I' : G.Inputs} (h : SameOn L I I') (c : G.F) (r : ℕ) (w : G.Seen) : Setting.term c L r w I = Setting.term c L r w I' := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;> simp only [Setting.term, keep]
  · split_ifs with e
    · rw [h.x a e.2, h.μ a e.2]
    · rfl
  · simp only [element, h.claim, h.level]
theorem SameOn.delta {I I' : G.Inputs} (h : SameOn L I I') (w : G.Seen) : Setting.delta L w I = Setting.delta L w I' := by
  simp only [Setting.delta, h.claim]
theorem points_same {pid : G.Dg} (h1 : ∀ U : Sets G.T G.f, j ∉ U.1 → t.draw pid (group L U) = t'.draw pid (group L U))
    (h2 : ∀ U : Sets G.T G.f, j ∉ U.1 → ∀ a ∈ L.atts, t.bits pid (group L U) a = t'.bits pid (group L U) a) :
    SameOn L (points L j t pid) (points L j t' pid) := by
  refine ⟨fun a ha => funext fun i => ?_, fun a _ => funext fun p => ?_, funext fun i => funext fun m => ?_, ?_⟩
  · rcases i with i | ⟨s, m⟩ <;> simp only [points, inputs]
    · exact Seeds.Proof.point_congr _ fun U hU => by rw [h1 U hU]
    · exact Seeds.Proof.point_congr _ fun U hU => by simp only [without, h2 U hU a ha]
  all_goals simp only [points, inputs]; exact Seeds.Proof.point_congr _ fun U hU => by rw [h1 U hU]
theorem Sees.termOf (h : Sees L j v t t') : Setting.termOf L v t j = Setting.termOf L v t' j := (points_same h.draw h.bits).term ..
theorem Sees.blinded (h : Sees L j v t t') (w : Fin G.T) : Setting.blinded L v t w j = Setting.blinded L v t' w j := by
  unfold Setting.blinded
  rw [(points_same h.draw h.bits).delta, Seeds.Proof.point_congr (p' := fun U => t'.blind v.now (group L U) w) _ fun U hU => by
    rw [h.blind U hU]]
theorem Sees.toward (h : Sees L j v t t') (w : Fin G.T) : toward L v t w j = toward L v t' w j := by
  simp only [Setting.toward, h.blinded, h.verdict]
theorem Sees.send (h : Sees L j v t t') : send L j v t = send L j v t' := by
  simp only [Setting.send, message, h.termOf, h.toward, padOf, h.pad]
/-- The bits agree at the sets of the layout that a corrupt party holds, for the attempts of the pool. -/
def Agree (L : G.Lay) (b b' : G.Group → G.Bits) : Prop :=
  ∀ U : Sets G.T G.f, ¬ G.Secret (group L U) → ∀ a ∈ L.atts, b (group L U) a = b' (group L U) a
theorem Agree.sees {B : G.Dg → G.Group → G.Bits} (h : Agree L (B v.pid) (t.bits v.pid)) {l : Fin G.T} (hl : ¬ Honest L l) :
    Sees L l v { t with bits := B } t :=
  ⟨fun _ _ => rfl, fun U hU => h U fun s => hU ((Pingo.Engine.Proof.secret_group L U).1 s l hl), fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
theorem kappa_bits {B : G.Dg → G.Group → G.Bits} (h : Agree L (B v.pid) (t.bits v.pid)) :
    kappa L v { t with bits := B } = kappa L v t :=
  sum_congr rfl fun l hl => by rw [(h.sees (mem_filter.1 hl).2).termOf]; rfl
theorem kappaTo_bits {B : G.Dg → G.Group → G.Bits} (h : Agree L (B v.pid) (t.bits v.pid)) (w) :
    kappaTo L v { t with bits := B } w = kappaTo L v t w :=
  sum_congr rfl fun l hl => by rw [(h.sees (mem_filter.1 hl).2).blinded]
theorem send_bits {B : G.Dg → G.Group → G.Bits} (h : Agree L (B v.pid) (t.bits v.pid)) (l : G.Log) (d) :
    l.send { t with bits := B } d L j v = l.send t d L j v := by
  unfold Log.send
  split_ifs
  · simp only [Log.round, kappa_bits h]
  · congr 1; funext u; simp only [Log.verdict, kappaTo_bits h]
theorem passes_bits {B : G.Dg → G.Group → G.Bits} (h : Agree L (B v.pid) (t.bits v.pid)) (l : G.Log) (y) :
    l.Passes { t with bits := B } L j v y ↔ l.Passes t L j v y := by simp only [Log.Passes, kappaTo_bits h]
/-- The view after the answer `a` of the chain to the reply `m`. -/
def next (L : G.Lay) (v : G.View) (m : G.Msg) (a : G.Dg × G.Coins) : Option G.View :=
  if IsLevel L (v.len + 1) ∧ Pingo.Engine.IsNode G.node (a.2 G.first) then none else some (v.snoc (keep L (v.len + 1) m) a.2 a.1)
theorem next_pid {m a v'} (h : next L v m a = some v') : v'.pid = v.pid := by
  unfold next at h
  split_ifs at h
  cases h; rfl
end General

section Alt
/-- The setting with other corrupt parties and another way to read replies. -/
abbrev alt (G : Setting) (C : Finset G.Party) (rd : G.Lay → ℕ → G.Str → Option G.Msg) : Setting := { G with corrupt := C, read := rd }
variable {G : Setting} {C C' : Finset G.Party} {rd rd' : G.Lay → ℕ → G.Str → Option G.Msg} (L : G.Lay)
/-- Drawn values, a table and a view of one form as those of another. -/
def altI (I : (alt G C' rd').Inputs) : (alt G C rd).Inputs := ⟨I.x, I.μ, I.level, I.last⟩
def altT (t : (alt G C' rd').Table) : (alt G C rd).Table :=
  ⟨fun n A => ⟨(t.draw n A).fair, (t.draw n A).mask, (t.draw n A).level, (t.draw n A).last⟩, t.bits, t.blind, t.pad, t.verdict⟩
def altV (v : (alt G C' rd').View) : (alt G C rd).View := ⟨v.pid, v.steps⟩
theorem alt_claim (w : G.Seen) (I : (alt G C' rd').Inputs) (i : ℕ) :
    Setting.claim (G := alt G C rd) L w (altI I) i = Setting.claim (G := alt G C' rd') L w I i := by
  induction i with
  | zero =>
    simp only [Setting.claim, batch]
    congr 1 <;> funext i <;> rw [show Setting.pairs (G := alt G C rd) L = Setting.pairs (G := alt G C' rd') L from rfl] <;>
      generalize (Setting.pairs (G := alt G C' rd') L)[i]? = o <;> rcases o with _ | ⟨q, a⟩ <;> rfl
  | succ i ih => simp only [Setting.claim, ih]; rfl
theorem alt_points (j) (t : (alt G C' rd').Table) (pid) :
    points (G := alt G C rd) L j (altT t) pid = altI (points (G := alt G C' rd') L j t pid) := by
  simp only [points, inputs, altI]
  congr 1
  funext a i
  rcases i with i | ⟨s, l⟩ <;> rfl
theorem alt_now (v : (alt G C' rd').View) : (altV v : (alt G C rd).View).now = v.now := by
  unfold View.now
  rw [show (altV v : (alt G C rd).View).len = v.len from rfl]
  cases v.len <;> rfl
theorem alt_term (c r) (w : G.Seen) (I : (alt G C' rd').Inputs) :
    term (G := alt G C rd) c L r w (altI I) = term (G := alt G C' rd') c L r w I := by
  simp only [term, element, alt_claim]; rfl
theorem alt_toward (v : (alt G C' rd').View) (t : (alt G C' rd').Table) (w j) :
    toward (G := alt G C rd) L (altV v) (altT t) w j = toward (G := alt G C' rd') L v t w j := by
  simp only [toward, blinded, alt_now, delta, alt_points]
  rw [alt_claim]; rfl
theorem alt_message (v : (alt G C' rd').View) (t : (alt G C' rd').Table) (j) :
    message (G := alt G C rd) L (altV v) (altT t) j = message (G := alt G C' rd') L v t j := by
  simp only [message, termOf, padOf, alt_now, alt_points]
  exact congrArg₂ _ (alt_term L ..) rfl
end Alt

variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
variable {L : Layout Γ} {j : Place Γ}
theorem advance_eq {Q : Type} {R : Q → Type} (ask : (z : (κ.setting C).Hash) → Prog Q R (Hash.Ans _ z)) (v : (κ.setting C).View)
    (e : κ.Msg) : advance ask (κ.lay L) v e = if keep (G := κ.bare) (κ.lay L) (v.len + 1) e = e then
      next (G := κ.setting C) (κ.lay L) v e <$> ask (.chain (v.len + 1) v.now e) else pure none := by
  unfold advance
  by_cases h : keep (G := κ.bare) (κ.lay L) (v.len + 1) e = e
  · simp only [if_pos h]; rfl
  · simp only [if_neg h]
theorem recast_len (v : κ.own.View) : (recast C v).len = v.len := rfl
theorem recast_now (v : κ.own.View) : (recast C v).now = v.now := by
  unfold View.now
  rw [recast_len]
  cases v.len <;> rfl
theorem recast_last : last (G := κ.setting C) (κ.lay L) = last (G := κ.own) (κ.lay L) := rfl
theorem recast_next (v : κ.own.View) (m a) :
    next (G := κ.setting C) (κ.lay L) (recast C v) m a = (next (G := κ.own) (κ.lay L) v m a).map (recast C) := by
  unfold next
  by_cases h : IsLevel (G := κ.own) (κ.lay L) (v.len + 1) ∧ Pingo.Engine.IsNode κ.own.node (a.2 κ.own.first)
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h
theorem recast_toward (v : κ.own.View) (S B w) :
    toward (κ.lay L) (recast C v) (κ.table C S B) w j = toward (κ.lay L) v (κ.table ∅ S B) w j :=
  alt_toward (G := κ.bare) (κ.lay L) v (κ.table ∅ S B) w j
theorem recast_message (v : κ.own.View) (S B) :
    message (κ.lay L) (recast C v) (κ.table C S B) j = message (κ.lay L) v (κ.table ∅ S B) j :=
  alt_message (G := κ.bare) (κ.lay L) v (κ.table ∅ S B) j
theorem recast_send (v : κ.own.View) (S B) :
    κ.sent (send (κ.lay L) j (recast C v) (κ.table C S B)) = κ.sent (send (κ.lay L) j v (κ.table ∅ S B)) := by
  unfold send
  by_cases h : v.len < last (G := κ.own) (κ.lay L)
  · rw [if_pos h, if_pos (show (recast C v).len < last (G := κ.setting C) (κ.lay L) from h), recast_message]; rfl
  · rw [if_neg h, if_neg (show ¬ (recast C v).len < last (G := κ.setting C) (κ.lay L) from h)]
    simp only [recast_toward]; rfl
theorem recast_coins (v : κ.own.View) : shownCoins (recast C v).seen = shownCoins v.seen := rfl
theorem sent_send (v : (κ.setting C).View) (t) : κ.sent (send (κ.lay L) j v t) ≠ none := by unfold send; split_ifs <;> simp [Arith.sent]
theorem sent_log (l : (κ.setting C).Log) (t d v) : ∀ o ∈ (l.send t d (κ.lay L) j v).support, κ.sent o.1 ≠ none := fun o ho => by
  unfold Log.send at ho
  split_ifs at ho <;> obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · unfold Log.round; split_ifs <;> simp [Arith.sent]
  · simp [Log.verdict, Arith.sent]
theorem group_lay (U) : group (G := κ.setting C) (κ.lay L) U = L.group U := by
  simp only [group, Layout.group, Seeds.group, compl_eq_univ_sdiff]; rfl
theorem opens_eq {i : Party Γ} (h : L.S j = i) (ν list) : opens (G := κ.setting C) i ν (L, list) =
    if list j = ν then some (κ.lay L, j) else none := by
  simp only [opens, Option.bind_some]
  have one : ∀ l, (κ.lay L).S l = i → l = j := fun l e => L.S.injective (e.trans h.symm)
  split_ifs with a b b
  · rw [one _ a.choose_spec.1]
  · exact absurd (one _ a.choose_spec.1 ▸ a.choose_spec.2) b
  · exact absurd ⟨j, h, b⟩ a
  · rfl
section Reads
variable {Q σ α β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {u : σ}
theorem fixed_map {p : Prog Q R α} {a : α} (e : lawWith h p u = .pure (a, u)) (f : α → β) :
    lawWith h (f <$> p) u = .pure (f a, u) := by rw [lawWith_map, e, PMF.pure_map]
theorem fixed_seq {p : Prog Q R α} {a : α} (e : lawWith h p u = .pure (a, u)) (f : α → Prog Q R β) :
    lawWith h (p >>= f) u = lawWith h (f a) u := by rw [lawWith_seq, e, PMF.pure_bind]
theorem fixed_each {n : ℕ} {f : Fin n → Prog Q R α} {g : Fin n → α} (e : ∀ i, lawWith h (f i) u = .pure (g i, u)) :
    lawWith h (each n f) u = .pure (g, u) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim _ _)
  | succ n ih =>
    refine (fixed_seq (e 0) _).trans ((fixed_seq (ih fun i => e i.succ) _).trans ?_)
    exact congrArg (fun x => PMF.pure (x, u)) (Fin.cons_self_tail g)
theorem fixed_every {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {g : ι → α} (e : ∀ i, lawWith h (f i) u = .pure (g i, u)) :
    lawWith h (every f) u = .pure (g, u) :=
  (fixed_map (fixed_each (g := fun n => g ((Fintype.equivFin ι).symm n)) fun _ => e _) _).trans
    (congrArg (fun x => PMF.pure (x, u)) (funext fun i => by simp))
theorem fixed_below {n : Serial} {z : α} {f : Serial → Prog Q R α} {g : Serial → α} (e : ∀ k, lawWith h (f k) u = .pure (g k, u)) :
    lawWith h (below n z f) u = .pure (fun k => if k < n then g k else z, u) :=
  (fixed_map (fixed_each (g := fun k => g (k.castLE n.2.le)) fun _ => e _) _).trans
    (congrArg (fun x => PMF.pure (x, u)) (funext fun k => by
      by_cases c : k < n
      · rw [if_pos c, dif_pos (show k.val < n.val from c)]; rfl
      · rw [if_neg c, dif_neg (show ¬ k.val < n.val from c)]))
theorem fixed_gather {ι : Type} [Fintype ι] [Inhabited α] {G : ι → Finset (Party Γ)} {f : Finset (Party Γ) → Prog Q R α}
    {g : Finset (Party Γ) → α} (e : ∀ A, lawWith h (f A) u = .pure (g A, u)) :
    ∃ x, lawWith h (gather G f) u = .pure (x, u) ∧ ∀ i, x (G i) = g (G i) :=
  ⟨_, fixed_map (fixed_every (g := fun i => g (G i)) fun _ => e _) _, fun i =>
    FactorsThrough.extend_apply (g := fun i => g (G i)) (fun _ _ k => congrArg g k) _ i⟩
theorem mem_lay {a : Serial × Serial} : a ∈ (κ.lay L).atts ↔ a.1 < L.blocks ∧ a.2 < L.size := by
  obtain ⟨b, k⟩ := a
  simp [Arith.lay, upTo]
theorem fixed_bits {read : Finset (Party Γ) → Serial → Serial → Place Γ → Fin 13 → Prog Q R Bool}
    {g : Finset (Party Γ) → Serial → Serial → Place Γ → Fin 13 → Bool} (e : ∀ A b k p l, lawWith h (read A b k p l) u = .pure (g A b k p l, u)) :
    ∃ x, lawWith h (κ.bitsOf L read) u = .pure (x, u) ∧
      ∀ U, ∀ a ∈ (κ.lay L).atts, x (L.group U) a = fun s l => g (L.group U) a.1 a.2 (κ.seat a.1 s) l := by
  obtain ⟨x, a, b⟩ := fixed_gather (G := L.group) fun A => fixed_map (fixed_below (n := L.blocks) (z := default) fun b =>
    fixed_below (n := L.size) (z := default) fun k => fixed_every fun s => fixed_every fun l => e A b k (κ.seat b s) l) uncurry
  refine ⟨x, a, fun U y hy => ?_⟩
  obtain ⟨h1, h2⟩ := mem_lay.1 hy
  rw [b]
  simp only [uncurry, if_pos h1, if_pos h2]
end Reads
theorem mem_lay_group {U : Sets Γ.row.T Γ.row.f} (h : j ∉ U.1) : L.S j ∈ L.group U := by
  simp only [Layout.group, Seeds.group, mem_map, mem_compl]
  exact ⟨j, h, rfl⟩
/-- What a signer reads of its streams. -/
theorem law_streams {σ : Type} {h : (x : κ.Ora ⊕ Read κ) → σ → PMF (Two κ.Ans Read.Ans x × σ)} {u : σ} {z : Tapes Γ × κ.Pages}
    (hh : ∀ x : Read κ, h (.inr x) u = .pure (x.answer (some (L.S j)) z, u)) (v : κ.own.View) :
    ∃ t, lawWith h (streams L j v) u = .pure (t, u) ∧ Sees (κ.lay L) j v t (κ.table ∅ z.2 (bitsAt κ z.1)) := by
  have page : ∀ g, ∃ x, lawWith h (gather (Sum.elim L.group fun l => {L.S j, L.S l}) fun A =>
      call (R := Two κ.Ans Read.Ans) (.inr (.page A g))) u = .pure (x, u) ∧ (∀ U, j ∉ U.1 → x (L.group U) = z.2 (L.group U) g) ∧
      ∀ l, x {L.S j, L.S l} = z.2 {L.S j, L.S l} g := fun g => by
    obtain ⟨x, a, b⟩ := fixed_gather (G := Sum.elim L.group fun l => {L.S j, L.S l}) fun A =>
      (lawWith_call (h := h) (.inr (.page A g)) u).trans (hh _)
    refine ⟨x, a, fun U hU => (b (.inl U)).trans (if_pos ⟨_, rfl, mem_lay_group hU⟩),
      fun l => (b (.inr l)).trans (if_pos ⟨_, rfl, mem_insert_self _ _⟩)⟩
  obtain ⟨x, x1, x2, x3⟩ := page v.pid
  obtain ⟨y, y1, y2, y3⟩ := page v.now
  obtain ⟨b, b1, b2⟩ := fixed_bits (κ := κ) (L := L) fun A b k p l =>
    (lawWith_call (h := h) (.inr (.cell A (.bit v.pid b k p l))) u).trans (hh _)
  have now : ∀ A, x A = z.2 A v.pid → y A = z.2 A v.now → (if v.now = v.pid then x A else y A) = z.2 A v.now := fun A a c => by
    split_ifs with e
    · rw [a, e]
    · exact c
  have pr : ∀ l, pair (G := κ.own) (κ.lay L) j l = {L.S j, L.S l} := fun l => by
    ext; simp [pair, Arith.lay]
  refine ⟨_, (fixed_seq x1 _).trans ((fixed_seq y1 _).trans (fixed_seq b1 _)), fun U hU => ?_, fun U hU a ha => ?_,
    fun U hU => ?_, fun r l => ?_, fun l => ?_⟩
  · simp only [Arith.table, group_lay, if_true, x2 U hU]
  · simp only [Arith.table, group_lay, b2 U a ha]
    funext s l
    exact if_pos ⟨_, rfl, mem_lay_group hU⟩
  · simp only [Arith.table, group_lay, now _ (x2 U hU) (y2 U hU)]
  · simp only [Arith.table, pr, now _ (x3 l) (y3 l)]
  · simp only [Arith.table, pr, now _ (x3 l) (y3 l)]
/-- What the reduction reads of the known bits. -/
theorem law_known {σ : Type} {h : (x : Move (scheme Γ)) → σ → PMF (x.Reply × σ)} {u : σ} {T : Tapes Γ}
    (hh : ∀ c ∈ C, ∀ A x, c ∈ A → h (.ideal (some c) (.read A x)) u = .pure (some (T A x), u)) (pid : Dig) :
    ∃ b, lawWith h (κ.bitsOf L (Relay.known C pid)) u = .pure (b, u) ∧ Agree (G := κ.setting C) (κ.lay L) b (bitsAt κ T pid) := by
  obtain ⟨b, b1, b2⟩ := fixed_bits (κ := κ) (L := L) (h := h) (u := u) (read := Relay.known C pid)
    (g := fun A b k p l => if ∃ c ∈ C, c ∈ A then T A (.bit pid b k p l) else false) fun A b k p l => by
      unfold Relay.known
      by_cases e : ∃ c ∈ C, c ∈ A
      · rw [dif_pos e, if_pos e]
        exact fixed_map ((lawWith_call (h := h) _ u).trans (hh _ e.choose_spec.1 A _ e.choose_spec.2)) _
      · rw [dif_neg e, if_neg e]; rfl
  refine ⟨b, b1, fun U hU a ha => ?_⟩
  rw [group_lay] at hU ⊢
  rw [b2 U a ha]
  funext s l
  obtain ⟨c, h1, h2⟩ := not_disjoint_iff.1 hU
  exact if_pos ⟨c, h2, h1⟩
theorem masked_eq {P : (κ.setting C).Pool} {z : Ideal Γ} {ρ : Pingo.Engine.Proof.Fairs (κ.setting C)} {pid : Dig}
    (h1 : P.lay = κ.lay L) (h2 : P.coins = fun a => (Γ.circuit.coin (ρ pid a) : ℤ)) (h3 : z.fair = fairOf ρ) :
    P.masked (bitsAt κ z.tapes pid) = uncurry (z.coins pid L) := by
  funext ⟨b, k⟩
  simp only [Pool.masked, h1, h2, uncurry, Ideal.coins, h3, mem_lay]
  split_ifs with e
  · have act : Γ.actives b = univ.map (κ.seat b) := by
      ext p
      exact (mem_filter.trans (and_iff_right (mem_univ _))).trans
        ⟨fun ⟨a, e⟩ => mem_map.2 ⟨a, mem_univ _, e⟩, fun k => (mem_map.1 k).imp fun _ e => e.2⟩
    rw [act, Coin.masked, Coin.masked, sum_map]
    simp only [group_lay]
    rfl
  · rfl

variable {T : Tapes Γ} {B : Dig → Finset (Party Γ) → κ.bare.Bits} {A : Finset (Party Γ)}
theorem bitsAt_mix (pid : Dig) : bitsAt κ (mixT C T B) pid = pick (G := κ.setting C) (B pid) (bitsAt κ T pid) := by
  funext A a s l
  by_cases h : Disjoint A C
  · have e : ∃ s', κ.seat a.1 s' = κ.seat a.1 s := ⟨s, rfl⟩
    rw [pick, if_pos (show (κ.setting C).Secret A from h), bitsAt, mixT, if_pos h, cellOf, dif_pos e,
      (κ.seat a.1).injective e.choose_spec]
  · rw [pick, if_neg (show ¬ (κ.setting C).Secret A from h), bitsAt, mixT, if_neg h]; rfl
theorem table_mix (S : κ.Pages) (t : (κ.setting C).Table) :
    κ.table C (mixS C S t) (bitsAt κ (mixT (κ := κ) C T t.bits)) = t.mix (κ.table C S (bitsAt κ T)) := by
  simp only [Arith.table, Table.mix]
  congr 1
  · funext n A
    by_cases h : Disjoint A C
    · rw [pick, if_pos (show (κ.setting C).Secret A from h), mixS, if_pos h]
    · rw [pick, if_neg (show ¬ (κ.setting C).Secret A from h), mixS, if_neg h]
  · funext n; exact bitsAt_mix n
  · funext n A
    by_cases h : Disjoint A C
    · rw [pick, if_pos (show (κ.setting C).Secret A from h), mixS, if_pos h]
    · rw [pick, if_neg (show ¬ (κ.setting C).Secret A from h), mixS, if_neg h]
  · funext r n A
    by_cases h : Disjoint A C
    · rw [pick, if_pos (show (κ.setting C).Secret A from h), mixS, if_pos h]
    · rw [pick, if_neg (show ¬ (κ.setting C).Secret A from h), mixS, if_neg h]
  · funext n A
    by_cases h : Disjoint A C
    · rw [pick, if_pos (show (κ.setting C).Secret A from h), mixS, if_pos h]
    · rw [pick, if_neg (show ¬ (κ.setting C).Secret A from h), mixS, if_neg h]
theorem cellOf_mix (pid b k p l) : cellOf κ T A (fun _ => bitsAt κ (mixT C T B) pid A) (.bit pid b k p l) =
    mixT C T B A (.bit pid b k p l) := by
  by_cases h : ∃ s, κ.seat b s = p
  · rw [cellOf, dif_pos h, bitsAt, h.choose_spec]
  · rw [cellOf, dif_neg h, mixT]
    split_ifs
    · rw [cellOf, dif_neg h]
    · rfl
theorem mixT_other {c : Cell Γ} (h : ∀ p b k j l, c ≠ .bit p b k j l) : mixT C T B A c = T A c := by
  simp only [mixT]; split_ifs
  · cases c <;> first | rfl | exact absurd rfl (h _ _ _ _ _)
  · rfl
theorem mixT_known (h : ¬ Disjoint A C) : mixT C T B A = T A := if_neg h
theorem mixS_known (h : ¬ Disjoint A C) (S : κ.Pages) (t) : mixS C S t A = S A := funext fun _ => if_neg h
end Pingo.Game.Engine
