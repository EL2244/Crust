import Graupel.Keygen.Joins.Witness.OneKeyRounds
import Graupel.Keygen.Joins.Witness.Won
import Graupel.Keygen.Joins.Proof.OneKey.Back
import Graupel.Witness.IdealKeygen.Resharing.Claims
/-! # One KEM key: the forger wins resharing -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common
open Graupel.Control (sure_bind sure_map sure_all Opens)

/-! ## Further calls with any answers -/
section
variable {O O' Y D α β τ : Type} {RO : O → Type} {RO' : O' → Type} {RY : Y → Type} {P : β → Prop}
/-- P holds for the answers g on O and for all answers to the other calls. -/
def Free (g : (z : O) → RO z) (P : β → Prop) : Prog (O ⊕ Y) (Two RO RY) β → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, Free g P (k b)
  | .ask (.inl z) k => Free g P (k (g z))
  | .ask (.inr _) k => ∀ r, Free g P (k r)
variable {g : (z : O) → RO z}
theorem Free.bind {γ : Type} {Q : γ → Prop} {p : Prog (O ⊕ Y) (Two RO RY) β} {f : β → Prog (O ⊕ Y) (Two RO RY) γ} (h : Free g P p)
    (e : ∀ a, P a → Free g Q (f a)) : Free g Q (p >>= f) := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => cases x; exacts [ih _ h, fun r => ih r (h r)]
theorem free_all (p : Prog (O ⊕ Y) (Two RO RY) β) : Free g (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => cases x; exacts [ih _, ih]
theorem Free.on {p : Prog (O ⊕ Y) (Two RO RY) β} (h : Free g P p) {H : (y : O ⊕ Y) → τ → Prog O RO (Two RO RY y × τ)}
    (e : ∀ z t, H (.inl z) t = (·, t) <$> call z) (t) : On g (p.serve H t) fun r => P r.1 := by
  induction p generalizing t with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m) t
  | ask x k ih =>
    rw [Prog.serve]
    cases x
    · rw [e]; exact ih _ h t
    · exact sure_bind.2 (sure_all _ fun r => ih _ (h _) _)
theorem Free.via {Y' : Type} {RY' : Y' → Type} {p : Prog (O ⊕ Y) (Two RO RY) β} (h : Free g P p)
    {H : (y : O ⊕ Y) → Prog (O ⊕ Y') (Two RO RY') (Two RO RY y)} (e : ∀ z, H (.inl z) = call (Sum.inl z)) : Free g P (p.via H) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    show Free g P (H x >>= fun r => (k r).via H)
    cases x
    · rw [e]; exact ih _ h
    · exact (free_all _).bind fun r _ => ih r (h r)
theorem Free.map {γ : Type} {Q : γ → Prop} {p : Prog (O ⊕ Y) (Two RO RY) β} {f : β → γ} (h : Free g (fun a => Q (f a)) p) : Free g Q (f <$> p) :=
  h.bind fun _ => id
theorem free_lookup {W V : Type} [Fintype V] [Nonempty V] {route : (z : O ⊕ W) → Prog ((O ⊕ Y) ⊕ W) (Two (Two RO RY) fun _ => V) (Two RO (fun _ => V) z)}
    {H : (y : (O ⊕ Y) ⊕ W) → (W → Option V) → Prog (O ⊕ Y) (Two RO RY) (Two (Two RO RY) (fun _ => V) y × (W → Option V))}
    (a : ∀ z, route (.inl z) = call (Sum.inl (Sum.inl z))) (b : ∀ z, route (.inr z) = call (Sum.inr z)) (c : ∀ z t, H (.inl z) t = (·, t) <$> call z)
    (d : ∀ z t, H (.inr z) t = Channels.Suite.lookup t z) (p : Prog (O ⊕ W) (Two RO fun _ => V) β) (t : W → Option V)
    (h : ∀ v : W → V, (∀ z, ∀ a ∈ t z, v z = a) → On (both g v) p P) : Free g (fun r => P r.1) ((p.via route).serve H t) := by
  induction p generalizing t with
  | ret a => exact h (fun z => (t z).getD (Classical.arbitrary V)) fun z v e => by rw [Option.mem_def.1 e]; rfl
  | draw q k ih => exact fun b m => ih b t fun v c => h v c b m
  | ask z k ih =>
    show Free g _ ((route z >>= fun r => (k r).via route).serve H t)
    rcases z with z | z
    · rw [a, serve_seq, serve_call, c]; exact ih _ t h
    rw [b, serve_seq, serve_call, d, Channels.Suite.lookup]
    rcases e : t z with _ | a
    · refine fun a _ => ih a _ fun v c => ?_
      have same : v z = a := c z a (update_self z (some a) t)
      refine same ▸ h v fun y b m => c y b ?_
      by_cases u : y = z
      · subst u; rw [e] at m; cases m
      · exact (update_of_ne u ..).trans m
    · exact ih a t fun v c => c z a e ▸ h v c
/-- The forger wins if the last step is won for all answers to the further calls. -/
def Lasts (F : Later (Oracle ⊕ Y) (Two Oracle.Ans RY) D α) (msg : Bytes) (f : PK → Sig → α) : Prop :=
  ∀ t : Table, (∃ s, Opens t.pk s) → ∀ l : List (Stored D), l ≠ [] → (∀ y ∈ l, y.secrets.table = t) → ∀ g : (z : Oracle) → z.Ans,
    Free g id (F.last (f t.pk (signature (fun x => g (.H x)) t.pk msg)) (l.foldr F.store F.init))
variable {F : Later (Oracle ⊕ Y) (Two Oracle.Ans RY) D α} {h : (y : Y) → τ → Prog Oracle Oracle.Ans (RY y × τ)} {msg f}
theorem under_stores {O : Type} {RO : O → Type} {F : Later (O ⊕ Y) (Two RO RY) D α} {h : (y : Y) → τ → Prog O RO (RY y × τ)} {t₀} (l : List (Stored D)) (s t) :
    l.foldr (F.under h t₀).store (s, t) = (l.foldr F.store s, t) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg ((F.under h t₀).store y) ih
theorem Lasts.under (w : Lasts F msg f) (t₀) : Wins (F.under h t₀) msg f := fun t o l ne same g => by
  refine On.support (P := id) (on_forger (F := F.under h t₀) (up := call) (G := g) (g := g) (out := f t.pk) (fun _ => rfl) ?_)
  show On g ((F.under h t₀).last _ (l.foldr _ (F.init, t₀))) id
  rw [under_stores]
  exact sure_map.2 ((w t o l ne same g).on (fun _ _ => rfl) _)
theorem Lasts.drawn (w : Lasts F msg f) (t₀) {γ : Type} (μ : PMF γ) (u : γ → τ) :
    Wins ((F.under h t₀).drawn (μ.map fun x => (F.init, u x))) msg f := fun t o l ne same g => by
  refine On.support (P := id) (on_forger (F := (F.under h t₀).drawn _) (up := call) (G := g) (g := g) (out := f t.pk) (fun _ => rfl) ?_)
  rw [drawn_stores]
  intro b m
  obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  show On g ((F.under h t₀).last _ (l.foldr _ (F.init, u k))) id
  rw [under_stores]
  exact sure_map.2 ((w t o l ne same g).on (fun _ _ => rfl) _)
end
end Graupel.Keygen.Joins.Control

namespace Graupel.Reshare.Joins.Moving.Control
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins Keygen.Joins.Control
open Graupel.Control (sure_bind sure_map sure_all Opens)
open Links.Joins (OneKey.real OneKey.ideal)

section
variable {E : Evaluator} {L : Line} {kem : Kem} {C : Finset (Seat L)} {R : ℕ} {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)}
  {σ : Slots} {party : Fin σ.U → Fin (L.n 0)} {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key}
  {F : Prims E L kem.CT} {c : Count} {α : Type} {win : Strong.Win E L (shown C J party G) α} {out : α → α} {msg} {f : PK → Sig → α}
theorem opener_stores (l : List (Stored J.late.Hist)) :
    l.foldr (opener C J party G F c win out).store (opener C J party G F c win out).init = (.inl l, fun _ => none) := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.foldr_cons, ih]; rfl
theorem opener_lasts (h : ∀ (w : Log (Reshare.scheme (kem := shown C J party G) F)), (∃ s, Opens w.pub.1.pk s) →
    w.events = C.toList.map (Event.corrupt (S := Reshare.scheme (kem := shown C J party G) F)) → ∀ G' : (z : Oracles) → z.Ans,
      Keygen.Joins.Control.On G' (win F [] (out (f w.pub.1.pk (signature (fun x => G' (.inl (.H x))) w.pub.1.pk msg))) w) id) :
    Lasts (opener C J party G F c win out) msg f := fun t o l ne same g => by
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain rfl := same y (.head _)
  rw [opener_stores]
  refine Free.map fun k _ ek => free_lookup (P := id) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ fun v _ => ?_
  generalize (_, k.2) = k'
  obtain ⟨a, b, -⟩ := line_stores (F := F) (kem := shown C J party G) (C := C) (c := c) (win := win) (out := out) k' l
  let M := moving (kem := shown C J party G) F C J.late c win out
  show Keygen.Joins.Control.On _ (M.last _ (M.store y (List.foldr M.store (Board.first (kem := shown C J party G) F C k') l))) id
  generalize List.foldr M.store (Board.first (kem := shown C J party G) F C k') l = s at a b
  have := h { s.g.log with pub := (y.secrets.table, s.rings.1) } o a (Keygen.Joins.Control.both g v)
  rw [← b] at this
  exact sure_map.2 (Graupel.Control.Sure.mono this fun _ => .inr)
theorem lasts_offering {K₀ P : Type} {κ : Capsule K₀} {X : Links.Joins.OneKey.Opener κ σ P J.late.Hist α} (h : Lasts X msg f) :
    Lasts (Links.Joins.OneKey.offering X) msg f := fun t o l ne same g => (h t o l ne same g).via fun _ => rfl
end
attribute [local irreducible] signature zero opener in
theorem won : Won := fun c E L kem C R J σ _ party G F few msg => by
  intro H All
  have all {α : Type} {win : Strong.Win E L (shown C J party G) α} {out f} (h : Lasts (opener C J party G F c win out) msg f) : All win out f :=
    ⟨h.under _, (lasts_offering h).drawn _ _ _, (lasts_offering h).drawn _ _ _⟩
  exact ⟨all (opener_lasts fun _ o e _ => line_plain (kem := shown C J party G) few e o), fun _ pos => all (opener_lasts fun w o e G' =>
    (congrArg (fun a => Keygen.Joins.Control.On G' (Strong.pointGoal (kem := shown C J party G) F [] a w) id) (first_one pos ..)).mpr (line_points (kem := shown C J party G) few e o))⟩

theorem reached : Reached := fun c E L kem C R J Q n none h hQ hn hR => by
  have any (T N : ℕ) (B : Finset Party) (e : B = ∅) (J : Links.Joint (Program.setup T N B R)) (h : Program.Sized T N ∅) (hn : N ≤ n) (hR : 23 * N ≤ R) :
      ∃ own, let J := { J with own }; ∃ Φ : Links.Rooted J.late, ∀ (α P : Type) (σ : Slots) (X : Links.Joins.OneKey.Opener (capsule kem) σ P J.late.Hist α)
      [AddCommGroup Key] (party : Fin σ.U → Fin N) G H (a : Fin N → Fin N → Fin σ.n) p, Sure (OneKey.real X H) p → Few p 4 0 →
        Links.Control.Laid party a → Injective party → (capsule kem).failure = 0 → ∃ A : Links.Joins.OneKey.Adversary (fun _ => True) X Q H,
          0 < Links.Joins.OneKey.forgery ⟨0, 0⟩ n party G A Φ ∧ Links.Joins.Bounded A 10 0 (1281 + N) (23 * N) 0 ∧
            ∀ y, (A y).Calls Sum.isRight (2 * N * N) := by
    subst e
    obtain ⟨own, Φ, all⟩ := Links.Joins.OneKey.Control.reached T N R J Q n h hQ hn hR
    exact ⟨own, Φ, fun α P σ X _ party G H a p s f l i z => ⟨_, all α _ P _ σ X party G H a p 4 0 (s.all _) f l i z⟩⟩
  obtain ⟨own, Φ, all⟩ := any _ _ _ none J h hn hR
  refine ⟨own, Φ, fun σ _ party G F a l i z => all _ _ σ _ party G _ a _ (won c E L kem C R _ σ party G F ?_ []).1.1 ((four _ _).1 _ _ _) l i z⟩
  rw [none]; exact h.2.2.2

theorem hosts : Hosts := fun L C few => by
  let S : Finset (Fin (L.n 0)) := {j | (Fin.ofNat 128 j.val : Party) ∉ bad C 0}
  have val (j : Fin (L.n 0)) : (Fin.ofNat 128 j.val : Party).val = j := Nat.mod_eq_of_lt (j.2.trans_le few)
  refine ⟨⟨#S, 0, Fin.elim0, id, fun s => s.elim0, fun s => s.elim0⟩, fun u => S.orderEmbOfFin rfl u, (S.orderEmbOfFin rfl).injective, fun i => ⟨?_, fun m => ?_⟩⟩
  · rintro ⟨u, e⟩
    obtain rfl : i = .ofNat 128 (S.orderEmbOfFin rfl u) := (Prod.mk.inj e).2
    exact mem_filter.2 ⟨mem_univ _, (val _).trans_lt (Fin.is_lt _), (mem_filter.1 (S.orderEmbOfFin_mem rfl u)).2⟩
  · obtain ⟨lt, out⟩ := (mem_filter.1 m).2
    have back : (Fin.ofNat 128 i.val : Party) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    obtain ⟨u, e⟩ : (⟨i, lt⟩ : Fin (L.n 0)) ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact mem_filter.2 ⟨mem_univ _, back.symm ▸ out⟩
    exact ⟨u, congrArg (Prod.mk 0) (back.symm.trans (congrArg (fun j : Fin (L.n 0) => Fin.ofNat 128 j.val) e.symm))⟩

theorem sidesWon : SidesWon := fun E L kem Z γ F C test c d msg fits => by
  intro A
  have e : Sides.answered A = AfterKeygen.Control.after F c d (AfterKeygen.Control.forger F msg) := funext fun y => by
    unfold Sides.answered Sides.blind
    exact (via_via ..).trans (via_self (AfterKeygen.Control.after F c d (AfterKeygen.Control.forger F msg) y))
  rw [e]
  exact ⟨fun y => (Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Links.Joins.Control.calls_none _)).law,
    AfterKeygen.Control.witnesses.1 E L _ F C test c d msg fits⟩
end Graupel.Reshare.Joins.Moving.Control
