import Refine.Rime.Statement.Named
import Refine.Rime.Proof.GameTop
import Refine.Rime.Proof.GameQuantum
import Refine.Rime.Proof.LoadModel
import Refine.Rime.Proof.Params
import Refine.Rime.Proof.Standard
import Rime.Proof.HashBytes.Read
import Rime.Proof.HashBytes.OrderSize
import Rime.Proof.HashBytes.Table
/-! # An approval under another name is refused, so names add no term -/
noncomputable section
namespace Rime.Tie.Named
variable [Form]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Shared.Games
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

/-! ## The calls of SHAKE256 show the name -/
theorem fits : (wire φ κ).Fits :=
  have i {n : ℕ} : Injective (B.bytes (n := n)) := fun _ _ => inj_B.1
  ⟨i (n := 2592), i (n := 1568), i (n := 1568), length_B (n := 2592), length_B (n := 1568)⟩
theorem form : MaskedForm pre := by show pre = _ ∨ pre = _; unfold pre; split <;> simp
section
variable (hρ : ρ ∈ served)
include hρ
theorem sound : (coding φ κ).Sound := Whole.sounds.2 ρ (served_rows hρ) _ _ fits form
def seen (g : Tables φ κ) (y : Bytes) : Dig := (Whole.stream (Whole.shown (coding φ κ) false y (g (.inr (.o y))))).cut 0 64
theorem shown_reads {z : Ora (T φ κ)} (good : Whole.Good (coding φ κ) z) (hz : ∀ rho, z ≠ .a rho) (o : B (coding φ κ).L) :
    (coding φ κ).reading (Whole.stream (Whole.shown (coding φ κ) false ((coding φ κ).code z) o)) z = (coding φ κ).reading (Whole.stream o) z := by
  rw [Whole.shown, if_neg (by simp), good.resolve_left fun ⟨rho, e⟩ => hz rho e]
  exact (sound hρ).fill z _ _ hz
theorem seen_point (g : Tables φ κ) {x : Point (G φ κ)} (hx : Whole.Small x) : (coding φ κ).reading
    (Whole.stream (Whole.shown (coding φ κ) false (input (wire φ κ) x) (g (.inr (.o (input (wire φ κ) x)))))) (.h x) = hk g.oracles x := by
  have good := Whole.good_small (C := coding φ κ) (sound hρ) ⟨fits, length_B (n := 1568), (masked_bounds ρ hρ).2.2,
    by show pre.length ≤ 16; unfold pre; split <;> decide⟩ hx
  exact shown_reads hρ good nofun _
theorem seen_name (g : Tables φ κ) {p : Description (G φ κ)} (hp : Names p) {b y} (hy : IsRecord p b y) :
    seen g (input (wire φ κ) (.group (seen g (input (wire φ κ) (.description p))) y.view
      (seen g (input (wire φ κ) (.publicValues y.publicValues))))) = gidAt g.oracles p y := by
  rw [show seen g (input (wire φ κ) (.description p)) = _ from seen_point hρ g (x := .description p) hp.1,
    show seen g (input (wire φ κ) (.publicValues y.publicValues)) = _ from seen_point hρ g (x := .publicValues _) fun j => (hy.1 j).1]
  exact seen_point hρ g (x := .group ..) trivial
end

/-! ## One call -/
omit [Form] in
theorem of_bind {x : Result α} {k : α → Result β} {z} (h : x >>= k = ok z) : ∃ a, x = ok a ∧ k a = ok z := by
  cases x using Result.cases with
  | _ => first
    | exact ⟨_, rfl, (bind_tc_ok ..).symm.trans h⟩
    | (have := congrArg Result.match h; simp only [bind_tc_vis, bind_tc_div, Result.match.ok, Result.match.vis, Result.match.div] at this; cases this)
omit [Form] in
theorem not_fail {e} {z : α} : (fail e : Result α) ≠ ok z := fun h => by
  have := congrArg Result.match h
  rw [Result.fail_eq_vis, Result.match.vis, Result.match.ok] at this; cases this
@[irreducible] def Ends (P : α → Prop) (x : Result α) : Prop := ∀ z, x = ok z → P z
section
variable {P : β → Prop}
theorem Ends.at {x z} (h : Ends P x) (e : x = ok z) : P z := by unfold Ends at h; exact h z e
theorem ends_ok {z} (h : P z) : Ends P (ok z) := by unfold Ends; exact fun _ e => Result.ok_injective e ▸ h
theorem ends_fail {e} : Ends P (fail e) := by unfold Ends; exact fun _ e => (not_fail e).elim
theorem ends_bind {x : Result α} {k} (h : ∀ a, Ends P (k a)) : Ends P (x >>= k) := by
  unfold Ends; exact fun _ e => let ⟨a, _, e⟩ := of_bind e; (h a).at e
theorem ends_elim {o : Option α} {a f} (h : Ends P a) (h' : ∀ x, Ends P (f x)) : Ends P (o.elim a f) := by cases o; exacts [h, h' _]
end
def namesOf (s : State φ κ) : List Dig := s.processes.map (·.2.2.gid)
def noteOf (s : State φ κ) : Noted φ κ := ⟨s.description, namesOf s⟩
section
variable [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → Links φ κ}
  {vk : Model.Keys ρ (φ.world κ)} {s s' : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world κ)} {r : Option Bytes} {c₁ : Key} {c₂ : Seed}
theorem serve_same {y} (h1 : ∀ p, y ≠ .name p) (h2 : ∀ i b, y ≠ .recover i b) (e : Tie.serve O c₁ c₂ y s = ok (r, s')) :
    s'.processes = s.processes ∧ s'.description = s.description := by
  cases y <;> try first | exact (h1 _ rfl).elim | exact (h2 _ _ rfl).elim
  all_goals
    refine Ends.at (P := fun z : _ × State φ κ => z.2.processes = s.processes ∧ z.2.description = s.description) ?_ e
    simp only [Tie.serve]
    repeat' first
      | with_reducible apply ends_bind | with_reducible apply ends_elim | with_reducible exact ends_fail
      | (with_reducible apply ends_ok; exact ⟨rfl, rfl⟩)
      | split | intro _ | exact ends_ok ⟨rfl, rfl⟩
theorem serve_recover {i b} (e : Tie.serve O c₁ c₂ (.recover i b) s = ok (r, s')) : s'.description = s.description ∧
    (r = none ∧ s'.processes = s.processes ∨ r = some [] ∧ ∃ p y x g, s.description = some p ∧ decode (IsRecord p (bytes b.val)) = some y ∧
      run O () (check p y) = some g ∧ s'.processes = s.processes ++ [(x, i, g)]) := by
  cases hp : s.description with
  | none => simp only [Tie.serve, hp, Option.elim_none] at e; cases Result.ok_injective e; exact ⟨hp, .inl ⟨rfl, rfl⟩⟩
  | some p =>
    simp only [Tie.serve, hp, Option.elim_some] at e
    split at e
    · cases Result.ok_injective e; exact ⟨hp, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨d, -, e⟩ := of_bind e
    obtain ⟨x | a, -, e⟩ := of_bind e
    swap; · cases Result.ok_injective e; exact ⟨hp, .inl ⟨rfl, rfl⟩⟩
    cases hy : decode (IsRecord p (bytes b.val)) with
    | none => simp only [hy, Option.bind_none, Option.elim_none] at e; exact (not_fail e).elim
    | some y =>
      cases hg : run O () (check p y) with
      | none => simp only [hy, Option.bind_some, hg, Option.elim_none] at e; exact (not_fail e).elim
      | some g =>
        simp only [hy, Option.bind_some, hg, Option.elim_some] at e
        cases Result.ok_injective e
        exact ⟨rfl, .inr ⟨rfl, p, y, x, g, rfl, hy, hg, rfl⟩⟩
omit X in
theorem not_empty {i : Fin ρ.n} {T : SignerSet (G φ κ)} (h : i ∈ T.1) (c e ctx msg) : ¬ Approves 0#u16 c e T ctx msg := fun a => by
  have := (testBit_setNo T.1 i).2 ⟨i.2, h⟩
  rw [← a.1] at this; simp at this
theorem pairing_none {R : Links φ κ} {x g a st q v hd T cms sum ctx msg} (S : Signs O R x g a st)
    (hq : R.pending g a q v (.reveal hd T cms sum ctx msg)) (hv : st.committed hd = some v) (k u c e other)
    (no : ¬ (dig k = g.gid ∧ Approves u c e T ctx msg)) : pairing x q k u c e other = ok none := by
  unfold pairing
  split
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.flagPair q v _ _ _ _ _ _ k u c e other hq hv)
    rw [OnPair] at h; rw [er, map_ok]
    split at h
    · obtain ⟨_, rfl, -⟩ := h; rfl
    · rw [if_pos (.inl no)] at h; obtain ⟨_, rfl, -⟩ := h; rfl
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.signPair q v _ _ _ _ _ _ k u c e other hq hv)
    rw [OnPair] at h; rw [er, map_ok]
    split at h
    · obtain ⟨_, rfl, -⟩ := h; rfl
    · rw [if_pos (.inl no)] at h; obtain ⟨_, rfl, -⟩ := h; rfl
theorem named_reveal (M : Meets O D L) (h : Sim O L ∅ vk s f m) (n b u c e w) :
    serve O c₁ c₂ (.reveal n b u c e, w) s = Tie.serve O c₁ c₂ (unnamed (namesOf s) (.reveal n b u c e, w)) s := by
  obtain ⟨e1, -, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · simp only [serve, unnamed, Tie.serve, e1, Option.elim_none]
  have nm : (namesOf s)[n]? = some g.gid := by simp only [namesOf, List.getElem?_map, e1, Option.map_some]
  by_cases own : w = g.gid
  · subst own; simp only [serve, unnamed, Tie.serve, e1, Option.elim_some, nm, if_true]
    refine congrArg (Option.elim _ _) (funext fun z => congrArg (bind _) (funext fun y => ?_))
    generalize decode _ = o
    rcases y with q | _ <;> rcases o with _ | _ | _ | _ | _ <;> rfl
  simp only [serve, unnamed, Tie.serve, e1, Option.elim_some, nm, if_neg fun a : some g.gid = some w => own (Option.some.inj a).symm]
  cases c0 : (s.kept n).committed (handle b) with
  | none => simp only [Option.elim_none]
  | some z =>
    have := (h.kept n).2 (handle b); rw [c0] at this
    obtain ⟨-, v, hv, hw⟩ := this
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).read z _ v b (hw.get hp e2))
    simp only [Option.elim_some, er, bind_tc_ok]
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val)) with
    | none => obtain ⟨_, rfl, -⟩ := h1 (reveal_none hd); rfl
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle (l := b.length) (by rw [List.take_of_length_le (by simp)]; exact y)
      have h3 := h2 _ _ _ _ _ _ y
      rw [if_neg (not_not.2 rfl)] at h3
      split at h3
      · obtain ⟨_, rfl, -⟩ := h3; rfl
      obtain ⟨q, rfl, hq⟩ := h3
      obtain ⟨r₁, e₁, h₁⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize w) u c e hq hv)
      obtain ⟨r₂, e₂, h₂⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize g.gid) 0#u16 c e hq hv)
      rw [if_pos fun t => own ((dig_arr w).symm.trans t.1)] at h₁
      rw [if_pos fun t => not_empty y.1 _ _ _ _ t.2] at h₂
      obtain ⟨_, rfl, -⟩ := h₁; obtain ⟨_, rfl, -⟩ := h₂
      simp only [e₁, e₂, bind_tc_ok]
theorem named_pair (M : Meets O D L) (h : Sim O L ∅ vk s f m) (n b u c e w) :
    serve O c₁ c₂ (.pair n b u c e, w) s = Tie.serve O c₁ c₂ (unnamed (namesOf s) (.pair n b u c e, w)) s := by
  obtain ⟨e1, -, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · simp only [serve, unnamed, Tie.serve, e1, Option.elim_none]
  have nm : (namesOf s)[n]? = some g.gid := by simp only [namesOf, List.getElem?_map, e1, Option.map_some]
  by_cases own : w = g.gid
  · subst own; simp only [serve, unnamed, Tie.serve, e1, Option.elim_some, nm, if_true, true_and]
    refine congrArg (Option.elim _ _) (funext fun z => congrArg (bind _) (funext fun y => ?_))
    generalize decode _ = o
    rcases y with q | _ <;> rcases o with _ | _ | _ | _ | _ <;> rfl
  simp only [serve, unnamed, Tie.serve, e1, Option.elim_some, nm, if_neg fun a : some g.gid = some w => own (Option.some.inj a).symm]
  cases c0 : (s.kept n).committed (handle b) with
  | none => simp only [Option.elim_none]
  | some z =>
    have := (h.kept n).2 (handle b); rw [c0] at this
    obtain ⟨-, v, hv, hw⟩ := this
    obtain ⟨r, er, h0⟩ := WP.spec_imp_exists ((S (m.kept n)).readPair z _ v b (hw.get hp e2))
    simp only [Option.elim_some, er, bind_tc_ok]
    split at h0
    · obtain ⟨_, rfl, -⟩ := h0; rfl
    obtain ⟨h1, h2⟩ := h0
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i ((bytes b.val).take (b.length - 48))) with
    | none => obtain ⟨_, rfl, -⟩ := h1 (reveal_none hd); rfl
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle y
      have h3 := h2 _ _ _ _ _ _ y
      rw [if_neg (not_not.2 rfl)] at h3
      split at h3
      · obtain ⟨_, rfl, -⟩ := h3; rfl
      obtain ⟨⟨q, other⟩, rfl, hq, -⟩ := h3
      have e₁ := pairing_none (S (m.kept n)) hq hv (arr 64#usize w) u c e other.deref fun t => own ((dig_arr w).symm.trans t.1)
      have e₂ := pairing_none (S (m.kept n)) hq hv (arr 64#usize g.gid) 0#u16 c e other.deref fun t => not_empty y.1 _ _ _ _ t.2
      simp only [e₁, e₂, bind_tc_ok, own, false_and, if_false, not_empty y.1]
/-- With a name, a call is the call of the game with no names. -/
theorem serve_named (M : Meets O D L) (h : Sim O L ∅ vk s f m) (y : Call φ κ × Dig) :
    serve O c₁ c₂ y s = Tie.serve O c₁ c₂ (unnamed (namesOf s) y) s := by
  obtain ⟨y, w⟩ := y
  cases y <;> first | exact named_reveal M h .. | exact named_pair M h .. | simp only [serve, unnamed]
end

/-! ## The whole game -/
omit [Form] in
theorem law_bind {Q σ : Type} {V : Q → Type} (h : (x : Q) → σ → PMF (V x × σ)) (p : Prog Q V α) (f : α → Prog Q V β) :
    ∀ s, lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p with
  | ret a => exact fun s => (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw l k ih => exact fun s => (congrArg l.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact fun s => (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
section
variable (code : Tables φ κ → rime.Ext) (g : Tables φ κ)
theorem law_hash (y : Bytes) (k : B (coding φ κ).L → Bare φ κ α) (s) : lawWith (Tie.host code g) (.ask (.inl (.inr y)) k) s =
    lawWith (Tie.host code g) (k (Whole.shown (coding φ κ) false y (g (.inr (.o y))))) s := by
  exact (congrArg (PMF.bind · _) (show Tie.host code g (.inl (.inr y)) s = .pure (Whole.shown _ false y (g (.inr (.o y))), s) from
    PMF.pure_map _ _)).trans (PMF.pure_bind ..)
theorem law_send {y s} {w : Key × Seed → Option Bytes × State φ κ}
    (h : ∀ τ, Tie.serve (X := code g) g.oracles τ.1 τ.2 y s = ok (w τ)) (k : Option Bytes → Bare φ κ α) {F : Key × Seed → α × State φ κ}
    (hk : ∀ τ, lawWith (Tie.host code g) (k (w τ).1) (w τ).2 = .pure (F τ)) : lawWith (Tie.host code g) (.ask (.inr y) k) s = (unif _).map F := by
  rw [lawWith, Tie.host, PMF.monad_map_eq_map, PMF.bind_map]
  simp only [comp_def, h, returned_ok, Option.getD_some, hk]
  rfl
theorem law_unname (hρ : ρ ∈ served) {vk} {s : State φ κ} {w : Key × Seed → Option Bytes × State φ κ} (hk : s.vk = vk)
    (names : ∀ p ∈ s.description, Names p) {y} (h : ∀ τ, Tie.serve (X := code g) g.oracles τ.1 τ.2 (unnamed (namesOf s) y) s = ok (w τ)) :
    lawWith (Tie.host code g) (unname vk (.inr y) (noteOf s)) s = (unif _).map fun τ => (((w τ).1, noteOf (w τ).2), (w τ).2) := by
  obtain ⟨y, q⟩ := y
  have plain (h1 : ∀ p, unnamed (namesOf s) (y, q) ≠ .name p) (h2 : ∀ i b, unnamed (namesOf s) (y, q) ≠ .recover i b) :
      lawWith (Tie.host code g) ((·, noteOf s) <$> send (unnamed (namesOf s) (y, q))) s =
      (unif _).map fun τ => (((w τ).1, noteOf (w τ).2), (w τ).2) := law_send code g h _ fun τ => by
    obtain ⟨e1, e2⟩ := serve_same (X := code g) h1 h2 (h τ)
    rw [show noteOf (w τ).2 = noteOf s by rw [noteOf, namesOf, e1, e2]; rfl]; rfl
  rcases y with p | i | ⟨n, b⟩ | ⟨i, b⟩ | ⟨i, gid⟩ | ⟨n, b, u, c, e⟩ | n | ⟨n, b⟩ | ⟨n, b, u, c, e⟩ | ⟨n, b⟩ | ⟨n, b⟩
  · refine law_send code g h _ fun τ => ?_
    rw [← Result.ok_injective (h τ), ← hk]
    by_cases c : s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, s.vk j = some (p.keys j)
    · rw [if_pos c, if_pos (show (noteOf s).description = none ∧ _ from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ ((noteOf s).description = none ∧ _) from c)]; rfl
  · exact plain nofun nofun
  · exact plain nofun nofun
  · refine law_send code g h _ fun τ => ?_
    obtain ⟨e1, ⟨e2, e3⟩ | ⟨e2, p, y, x, G', e3, e4, e5, e6⟩⟩ := serve_recover (X := code g) (h τ)
    · rw [show noteOf (w τ).2 = noteOf s by rw [noteOf, namesOf, e1, e3]; rfl, e2]; rfl
    have gid : G'.gid = gidAt g.oracles p y := by
      rw [run_check _ _ _ _ (decode_some e4)] at e5
      split at e5 <;> cases e5; rfl
    simp only [e2, noteOf, namesOf, e1, e6, e3, Option.bind_some, e4, Prog.bind, Option.map_eq_map, Option.map_some, List.map_append, List.map_cons,
      List.map_nil, gid, ← seen_name hρ g (names p e3) (decode_some e4)]
    exact (law_hash code g _ _ _).trans ((law_hash code g _ _ _).trans ((law_hash code g _ _ _).trans rfl))
  all_goals exact plain nofun nofun
end
variable {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → Links φ κ}
theorem run_same (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (g : Tables φ κ)
    (M : Meets (X := code g) g.oracles D L) (A : @Acknowledges _ _ _ _ (code g) g.oracles) (vk) (F : α → State φ κ → β)
    (p : Prog (Sent φ κ) (Heard φ κ) α) : ∀ s, (∃ f m, Sim g.oracles L ∅ vk s f m) →
      (lawWith (host code g) p s).map (fun z => F z.1 z.2) =
        (lawWith (Tie.host code g) (p.serve (unname vk) (noteOf s)) s).map fun z => F z.1.1 z.2 := by
  let _ := code g
  induction p with
  | ret a => exact fun s _ => (PMF.pure_map _ _).trans (PMF.pure_map (fun z : (α × Noted φ κ) × State φ κ => F z.1.1 z.2) ((a, _), s)).symm
  | draw l k ih =>
    exact fun s h => (PMF.map_bind _ _ _).trans ((congrArg l.bind (funext fun b => ih b s h)).trans (PMF.map_bind _ _ _).symm)
  | ask x k ih =>
    intro s h
    rw [lawWith, Prog.serve, law_bind, PMF.map_bind, PMF.map_bind]
    cases x with
    | inl o =>
      obtain ⟨z, m, e⟩ := (lifts φ κ).2.1 o
      rw [show host code g (.inl o) s = _ from e code g s, PMF.pure_bind,
        show lawWith (Tie.host code g) (unname vk (.inl o) (noteOf s)) s = .pure ((m (g z), noteOf s), s) from
          (congrArg (PMF.bind · _) (e code g s)).trans (PMF.pure_bind ..), PMF.pure_bind]
      exact ih _ s h
    | inr y =>
      obtain ⟨f, m, sim⟩ := h
      choose s' e k' using fun τ => keeps hρ M A sim τ (unnamed (namesOf s) y) fun _ _ => Finset.notMem_empty _
      rw [host, PMF.monad_map_eq_map, PMF.bind_map,
        law_unname code g hρ sim.vk1 (fun p a => (sim.names p (sim.desc ▸ a)).1) e, PMF.bind_map]
      refine congrArg _ (funext fun τ => ?_)
      simp only [comp_def, serve_named M sim, e, returned_ok, Option.getD_some]
      exact ih _ _ ⟨_, _, k' τ⟩
theorem wins_same (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (b k least weak) (A : Player φ κ (Model.Output ρ (φ.world κ))) : wins b code k least weak A = Standard.wins b code k least weak A.bare :=
  funext fun g => by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  refine congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seed => ?_))
  have ids : identities (κ := κ) seed = ok fun j => if j ∈ κ.C then none else
      if φ.made (hk g.oracles (.identity (seed j))) then some (φ.pub (hk g.oracles (.identity (seed j)))) else none :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
        rw [key_arr] at hr; dsimp only at hr
        rw [e, bind_tc_ok]; split at hr
        · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
        · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
  rw [ids, returned_ok, Option.elim_some, Option.elim_some]
  refine ite_congr rfl (fun _ => rfl) fun good => ?_
  have made (j) (hj : j ∉ κ.C) : φ.made (hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  refine (run_same hρ code g M ack _ (fun a s => s.crashed || decide (Standard.Forged b g.oracles k least weak a s.judged)) _
    ⟨seed, _, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩ ⟨Front.start, ⟨seed, _, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩,
      rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, by simp [hj, made j hj]⟩, rfl, rfl, fun _ a => by simp at a, rfl,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩).trans ?_
  rw [Player.bare, Standard.lawWith_map, PMF.map_comp]; rfl

/-! ## Counts -/
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
omit [Form] in
theorem calls_more {o : Q → Bool} {o' : Q' → Bool} (ora : ∀ x s, o x → Law.Calls o' (h x s) 1) (msg : ∀ x s, Law.Calls o' (h x s) 3)
    (p : Prog Q R α) : ∀ s n N, Law.Calls o p n → Law.Calls (!o ·) p N → Law.Calls o' (p.serve h s) (n + 3 * N) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw p k ih => exact fun s n N c c' b hb => ih b s n N (c b hb) (c' b hb)
  | ask x k ih =>
    intro s n N c c'
    have c1 := c.1; have c2 := c.2; have d1 := c'.1; have d2 := c'.2
    cases hx : o x
    · simp only [hx, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      exact Hop.calls_le (msg x s) (fun r => ih _ _ _ _ (c2 _) (d2 _)) (by omega)
    · simp only [hx, Bool.toNat_false, Bool.not_true, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      exact Hop.calls_le (ora x s hx) (fun r => ih _ _ _ _ (c2 _) (d2 _)) (by omega)
omit [Form] in
theorem calls_one {c : Q → Bool} {c' : Q' → Bool} (one : ∀ x s, Law.Calls c' (h x s) (c x).toNat) (p : Prog Q R α) :
    ∀ s n, Law.Calls c p n → Law.Calls c' (p.serve h s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw p k ih => exact fun s n c b hb => ih b s n (c b hb)
  | ask x k ih => exact fun s n c => Hop.calls_le (one x s) (fun r => ih _ _ _ (c.2 _)) (by have := c.1; omega)
end
theorem unname_calls (vk) (x : Sent φ κ) (t : Noted φ κ) :
    Law.Calls Sum.isLeft (unname vk x t) 3 ∧ Law.Calls (!·.isLeft) (unname vk x t) (!x.isLeft).toNat := by
  rcases x with o | ⟨y, q⟩
  · exact ⟨⟨show 1 ≤ 3 by decide, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  cases y
  case recover i b =>
    simp only [unname]
    generalize (t.description.bind fun p => (p, ·) <$> decode (IsRecord p (bytes b.val))) = z
    refine ⟨⟨Nat.zero_le _, fun r => ?_⟩, ⟨le_rfl, fun r => ?_⟩⟩ <;> rcases r with _ | v <;> rcases z with _ | ⟨p, y⟩ <;>
      first | trivial | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
            | exact ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨show 1 ≤ 1 by decide, fun _ => trivial⟩⟩⟩
  all_goals exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem once (vk) : ∀ (x : Sent φ κ) s, Sum.isLeft x → Law.Calls Sum.isLeft (unname vk x s) 1 := by
  rintro (z | y) s c
  exacts [⟨le_rfl, fun _ => trivial⟩, by cases c]
theorem same (R : Refines) : Same := fun _ _ hρ _ code hc A =>
  ⟨fun b k least weak => by rw [chance, wins_same R hρ code hc]; rfl, fun _ h =>
    ⟨fun vk => Law.calls_map.2 (calls_one _ (fun x s => (unname_calls vk x s).2) _ _ _ (h vk)), fun _ c vk =>
      Law.calls_map.2 (calls_more _ (once vk) (fun x s => (unname_calls vk x s).1) _ _ _ _ (c vk) (h vk))⟩⟩
theorem bounded (s : Same) (h : Standard.Bounded) : Bounded := by
  intro b h₁ h₂ φ ρ hρ κ code hc U i k pre weak w cap A qH qM calls sends ε δ d up
  obtain ⟨e, c⟩ := s φ ρ hρ κ code hc A
  rw [e, e]
  exact h b h₁ h₂ φ ρ hρ κ code hc U i k pre weak w cap A.bare _ qM ((c qM sends).2 qH calls) (c qM sends).1 δ d up
end Rime.Tie.Named
