import Graupel.Adaptive.Quantum.Proof.After.CountBase
/-! # After influenced keys: the counts of the three layers above the ideal signer -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided byMark costs_call costs_map costs_then costs_add costs_le costs_each costs_drawn costs_ite)
open Graupel.Falls.Wide (Setting Memory Store)
namespace Count
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-! ## The layer front -/
theorem profile_front : (front S F T N).Profile (isOracle F T N) (isOra S) id := by
  refine profile_through ?_ ?_ <;> rintro (z | _ | _ | _) s hx <;> try cases hx
  all_goals exact ⟨wide (.ora z), rfl, fun k => Wide.Steady.weigh_below rfl le_rfl⟩
theorem owns_front (d g e : ℕ) {w : Wide.Call E → ℕ} {k : ℕ} (l : ∀ x, w x ≤ byMark Wide.Call.isOra d g x) (lk : k ≤ g)
    {A : Adversary S F T N} {M : ℕ} (sends : Sends (isOracle F T N) A M) :
    Owns (front S F T N) (isOracle F T N) (sided (rate w k) e) A (3 * d + (16384 * M * d + 967866 * M * g)) := by
  have le (y : Wide.Call E ⊕ Empty) : sided w e y ≤ wideRate d g y := by
    rcases y with x | z; exacts [l x, z.elim]
  have wide' {α : Type} {p : Lower E α} {n} (h : Falls.Priced d g p n) :
      Whole.Costs (sided (rate w k) e) (p.via (widen (D' := Change) (C := S.Choice))) n := costs_widen (h.weaken le le_rfl)
  have one (z : Query) : Falls.Priced d g (wide (E := E) (.ora z)) d := costs_call _ le_rfl
  let Φ : (front S F T N).σ → ℕ → ℕ | .inl _, m => most d g m | .inr s, m => potential d g s.2.log.Corrupt s.2.notes m
  let Inv : (front S F T N).σ → Prop | .inl _ => True | .inr s => s.2.Named
  refine owns_run (fun m s n => Inv s ∧ Φ s m ≤ n) (fun x m s n hx v => ?_) ?_ sends fun i => spent_of (c := 3 * d)
    (L := fun y : Given E × (front S F T N).σ => ∃ t, y.2 = .inl t) (costs_map (wide' (costs_map (costs_le (one _) (fun _ =>
      costs_add (one _) fun _ => costs_add (m := 0) (one _) fun _ => trivial) (by omega))))) (leaves_map _ fun _ => ⟨_, rfl⟩)
    (Nat.le_add_right ..) fun y j ⟨t, h⟩ u => ?_
  · have step : ∃ c ≤ Φ s (m + 1), Whole.Costs (sided (rate w k) e) ((front S F T N).host x s) c ∧
        Leaves (fun y => Inv y.2 ∧ c + Φ y.2 m ≤ Φ s (m + 1)) ((front S F T N).host x s) := by
      have hs := v.1
      have stay (s : (front S F T N).σ) : 0 + Φ s m ≤ Φ s (m + 1) := by
        rw [Nat.zero_add]
        rcases s with _ | s
        exacts [(Nat.le_add_left ..).trans (most_step m), (Nat.le_add_left ..).trans (potential_step (Nat.le_succ _) (Nat.le_add_right ..))]
      have pay : g ≤ most d g (m + 1) := (Nat.le_add_right ..).trans (most_step m)
      have wait (x : Move (scheme F T N)) (hx : ¬ x.isOracle) (w) : Falls.Priced d g (waiting F T N x w) g := by
        rcases x with z | _ | i | ⟨_, x⟩
        exacts [(hx rfl).elim, trivial, costs_ite (fun _ => costs_map (Falls.priced_wide _)) trivial, x.elim]
      clear v
      rcases x with (x | y) | y <;> rcases s with ⟨_ | _, u⟩ | s
      · exact ⟨g, pay, costs_map (wide' (wait x hx u)), leaves_map _ fun _ => ⟨trivial, most_step m⟩⟩
      · exact ⟨g, pay, costs_map (wide' (wait x hx u)), leaves_map _ fun _ => ⟨trivial, most_step m⟩⟩
      · obtain ⟨n, a, b, c⟩ := After.priced_fronting (d := d) (g := g) x s.2 m hx hs
        exact ⟨n, a, costs_map (wide' b), leaves_bind (leaves_via' _ c) fun _ => id⟩
      · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inl (false, u))⟩
      · exact ⟨g, pay, ⟨lk, fun _ => trivial⟩, fun _ => ⟨fun _ => rfl, (Nat.add_le_add_left (empty_le ..) g).trans (most_step m)⟩⟩
      · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inr s)⟩
      · exact ⟨g, pay, ⟨lk, fun _ => trivial⟩, fun _ => ⟨trivial, most_step m⟩⟩
      · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inl (true, u))⟩
      · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inr s)⟩
    obtain ⟨c, a, b, u⟩ := step
    exact spent_of b u (a.trans v.2) fun r j u q => ⟨u.1, by have := u.2; have := v.2; omega⟩
  · rintro _ _ (_ | ⟨_ | _, _⟩) _ _ <;> trivial
  · rw [h]; exact ⟨trivial, show most d g M ≤ j by
      unfold most; rw [show 7226 * M + 128 * (7505 * M) = 967866 * M by omega]; omega⟩

/-! ## The layer imitate -/
theorem route_cell (K : Picked) (z : Gate.Edge ⊕ Wide.Cell) : ∃ (y : Gate.Edge ⊕ Wide.Cell) (f : _ → _),
    route K (.inr z) = .ask (.inr y) fun v => .ret (f v) := by
  rcases z with e | (_ | _ | ⟨⟨k, x⟩, i, j⟩ | _ | _)
  · simp only [route]; cases K e.1 with
    | none => exact ⟨.inl e, id, rfl⟩
    | some key => exact ⟨.inr (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2)), id, rfl⟩
  case inr.pad =>
    simp only [route, After.route]
    cases K (i, j) with
    | none => exact ⟨.inr (.pad ((k, x), i, j)), id, rfl⟩
    | some key => exact ⟨.inr (.prf key (.pad i j k x)), whole k, rfl⟩
  all_goals exact ⟨.inr _, id, rfl⟩
theorem weigh_reading (P : Setting E) (m : Memory E) (t : Store E) (z k) :
    Weigh Sums.Steady.looks k ((Wide.Steady.reading P m t).oracle P m z) (max k 2) := by
  obtain ⟨f, e, w⟩ := Wide.Steady.profile_imitate P.F P.n P.N (.ora z) (P.T, m, t, []) rfl
  exact weigh_unmap (weigh_unmap (e ▸ Wide.Steady.weigh_map _ (w k) :))
theorem profile_imitate : (imitate S F T N).Profile (isOra S) (looks S) (max · 2) := by
  refine profile_through ?_ ?_ <;> rintro x s hx <;> cases x <;> try cases hx
  · exact ⟨_, (congrArg _ (Common.via_map ..)).trans (Functor.map_map ..), fun k =>
      weigh_via (fun x u => ⟨x, id, u, rfl⟩) (route_cell _) (weigh_reading _ _ _ _ k)⟩
  · exact ⟨_, Functor.map_map .., fun k => weigh_reading _ _ _ _ k⟩
variable (d s g e : ℕ)
theorem spent_route (K : Picked) {p : Wide.Steady.Lower α} {n P} (u : Spent (sided (Sums.Call.rate d s g) e) p n P) :
    Spent (sided (Sums.Call.rate d s g) e) (p.via (route K)) n P := by
  refine spent_via ?_ u
  rintro (x | z) n l
  · exact ⟨l, fun _ => rfl⟩
  · obtain ⟨y, f, q⟩ := route_cell K z
    rw [q]; exact ⟨l, fun _ => rfl⟩
open Wide.Steady (awaited) in
theorem funded_imitate : ∃ Inv ψ, Funded (imitate S F T N) (rate (Wide.Steady.rate d s g e) g)
    (sided (rate (Sums.Call.rate d s g) g) e) Inv ψ (3 * d) 0 := by
  refine funded_through (φ := fun y : (Setting E × Picked) × Memory E × Store E × List (Digest × Party) =>
    Wide.Steady.owed g e (awaited y.2.2.2).toFinset y.2.1.listed y.2.2.1)
    (φ₀ := fun y : Table × Memory E × Store E => Wide.Steady.owed g e (awaited []).toFinset y.2.1.listed y.2.2) le_rfl (fun i j => spent_right ?_)
    (fun x ⟨⟨P, K⟩, m, t, l⟩ j n r => Spent.map (spent_route d s g e K (Wide.Steady.spent_answering P m x l j n r)))
    (fun x ⟨T', m, t⟩ j n r => Spent.map ?_) (fun _ _ => le_rfl) fun _ _ => le_rfl
  · refine ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ => ?_⟩⟩⟩
    show _ * 0 + e * 0 + j ≤ 3 * d + j - d - d - d
    omega
  · have stay : Wide.Steady.owed g e (awaited []).toFinset m.listed t + j ≤ n := (Nat.le_add_right ..).trans r
    cases x
    case ora z =>
      have r : Wide.Steady.owed g e (awaited []).toFinset m.listed t + j + max (max d s) (2 * e) ≤ n := r
      exact Spent.map (spent_of (Wide.Steady.costs_reading _ m _) (leaves_true _) (by omega) fun _ _ _ _ =>
        show Wide.Steady.owed g e (awaited []).toFinset m.listed t + j ≤ _ by omega)
    case mark i =>
      have r : Wide.Steady.owed g e (awaited []).toFinset m.listed t + j + (37 * d + 256 * s + 3 * g + 17409 * e) ≤ n := r
      refine spent_right (Spent.map (Spent.mono ((Wide.Steady.steady_follows ⟨F, T, N, T'⟩ (awaited []).toFinset).serve
        (P := ⟨F, T, N, T'⟩) (.mark i) m j t t n ?_) fun _ _ u => u.choose_spec.2.2))
      rw [Wide.Rates.of, if_neg nofun]; dsimp only [Memory.view]; omega
    all_goals exact stay

/-! ## The layer toSign -/
open Sums.Steady (strings take_one take_two costs_fetch strings_fall)
attribute [local irreducible] each
omit F in
theorem strings_serve {Z Y σ : Type} {R : Z → Type} (c : Sums.Code R Y σ) (t' : Table) (x : Sums.Call) (b : ∀ i, x ≠ .fall i) (t h) :
    Leaves (fun r => strings r.2.1 ≤ strings t + x.rate 0 0 128) (c.serve E t' T x (t, h)) := by
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z <;>
    first | exact (b _ rfl).elim | simp only [Sums.Code.serve, Sums.Call.rate]
  · exact leaves_map _ fun _ => le_rfl
  · split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => Nat.le_add_right ..,
      Nat.le_add_right ..]
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    split_ifs; swap; · exact Nat.le_add_right ..
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
    exact (take_two u fun _ h => nomatch h :)
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    split_ifs; · exact Nat.le_add_right ..
    exact leaves_map _ fun _ => (take_one u :)
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    exact leaves_map _ fun _ => (take_two u fun _ h => nomatch h :)
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    split_ifs; · exact Nat.le_add_right ..
    exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => (take_one u :)
  · split_ifs
    exacts [leaves_map _ fun _ => le_rfl, le_rfl]
omit F in
theorem costs_serve (v t') (x : Sums.Call) (a : ∀ z, x ≠ .look z) (y) : Whole.Costs (sided (Signer.Call.rate d s g) e)
    ((calling E v t').serve E t' T x y) (x.rate d e (35 * d + g)) := by
  obtain ⟨t, h⟩ := y
  have up (z) : Whole.Costs (sided (Signer.Call.rate d s g) e) ((calling E v t').up z) d := costs_call _ le_rfl
  have one (x) (o : Signer.Call.rate d s g x ≤ g) : Whole.Costs (sided (Signer.Call.rate d s g) e) (Sums.below x) g := costs_call _ o
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z <;>
    first | exact (a _ rfl).elim | simp only [Sums.Code.serve, Sums.Call.rate]
  · exact costs_map (up ..)
  · split_ifs
    swap; · trivial
    refine costs_le (costs_map (one _ le_rfl)) (fun _ => costs_add (up ..) fun _ => costs_map (costs_each fun _ =>
      costs_add (up ..) fun _ => up ..)) ?_
    have := nb.2; nlinarith
  · repeat' split
    any_goals trivial
    refine costs_le (n := g) (costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl))
      (fun _ => costs_add (costs_add (up ..) fun _ => costs_add (up ..) (m := 0) fun _ => trivial) fun _ => costs_add (m := 0)
        (costs_add (costs_each fun _ => up ..) fun _ => costs_map (costs_each fun _ => costs_map (up ..))) fun _ => trivial) (by omega)
  · repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
  · repeat' split
    any_goals trivial
    exact costs_then (costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl)) (by omega)
  · repeat' split
    any_goals trivial
    exact costs_le (costs_each fun _ => up ..) (fun _ => costs_map (costs_drawn fun _ => costs_add (m := 0) (one _ le_rfl) fun _ =>
      costs_drawn fun _ => costs_drawn fun _ => trivial)) (by omega)
  · split_ifs
    exacts [costs_map (costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)), trivial]
omit F in
theorem spent_summing (t' v) (x : Sums.Call) (y : Summing) (k j : ℕ) (r : s * strings y.1 + k + x.rate d e (35 * d + g + 128 * s) ≤ j) :
    Spent (sided (Signer.Call.rate d s g) e) (summing E T t' v x y) j fun r m => s * strings r.2.1 + k ≤ m := by
  obtain ⟨t, h⟩ := y
  have old (x : Sums.Call) (a : ∀ z, x ≠ .look z) (b : ∀ i, x ≠ .fall i) (r : s * strings t + k + x.rate d e (35 * d + g + 128 * s) ≤ j) :
      Spent (sided (Signer.Call.rate d s g) e) ((calling E v t').serve E t' T x (t, h)) j fun r m => s * strings r.2.1 + k ≤ m := by
    have le : x.rate d e (35 * d + g) + s * x.rate 0 0 128 ≤ x.rate d e (35 * d + g + 128 * s) := by
      cases x <;> first | exact (a _ rfl).elim | simp only [Sums.Call.rate]; omega
    exact spent_of (costs_serve T d s g e v t' x a _) (strings_serve T _ t' x b t h) (by omega) fun r m u v => by
      have := Nat.mul_le_mul_left s u; rw [Nat.mul_add] at this; omega
  cases x
  case look z =>
    refine Spent.map (spent_of (c := e) ?_ (leaves_true _) ((Nat.le_add_left ..).trans r) fun _ m _ (v : j ≤ m + e) =>
      show s * strings t + k ≤ m by have : s * strings t + k + e ≤ j := r; omega)
    exact costs_ite (fun _ => costs_map (Whole.costs_elim (costs_call _ le_rfl) fun _ => trivial)) trivial
  case fall i =>
    have r : s * strings t + k ≤ j := (Nat.le_add_right ..).trans r
    show Spent _ ((calling E v t').serve E t' T (.fall i) (t, h) >>= _) _ _
    simp only [Sums.Code.serve]
    split_ifs with c
    swap; · exact r
    have := congrArg (s * ·) (strings_fall t c.1)
    simp only [Nat.mul_add] at this
    exact fun v _ u _ => Spent.map (spent_of (costs_fetch d s g e i t.taken _) (leaves_true _) (by omega) fun _ m _ v =>
      show s * strings { t with fallen := insert i t.fallen } + k ≤ m by omega)
  all_goals exact old _ (fun _ h => Sums.Call.noConfusion h) (fun _ h => Sums.Call.noConfusion h) r
omit F
variable (E)
theorem funded_toSign : ∃ Inv ψ, Funded (toSign S E T) (rate (Sums.Call.rate d e (35 * d + g + 128 * s)) (35 * d + g + 128 * s))
    (sided (rate (Signer.Call.rate d s g) g) e) Inv ψ (3 * d) 0 := by
  refine funded_through (φ := fun y : (Table × (Party → RQ)) × Summing => s * strings y.2.1)
    (φ₀ := fun y : Table × Summing => s * strings y.2.1) (by omega)
    (fun i k => ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ =>
      show s * 0 + k ≤ 3 * d + k - d - d - d by omega⟩⟩⟩)
    (fun x y k j r => Spent.map (spent_summing T d s g e _ _ x y.2 k j r)) (fun x ⟨t', t, h⟩ k j r => ?_) (fun _ _ => le_rfl) fun _ _ => le_rfl
  have stay : s * strings t + k ≤ j := (Nat.le_add_right ..).trans r
  cases x
  case ora z => exact ⟨(Nat.le_add_left ..).trans r, fun _ => show s * strings t + k ≤ j - d by have : s * strings t + k + d ≤ j := r; omega⟩
  case fall i =>
    show Spent _ ((fun r => (r.1, t', r.2)) <$> (Sums.calling E t').serve E t' T (.fall i) (t, h)) _ _
    simp only [Sums.Code.serve]
    split_ifs with c
    swap; · exact stay
    have := congrArg (s * ·) (strings_fall t c.1)
    simp only [Nat.mul_add] at this
    exact fun _ _ _ _ => show s * strings { t with fallen := insert i t.fallen } + k ≤ j by omega
  all_goals exact stay
theorem profile_toSign : (toSign S E T).Profile (looks S) (lowest S) (max · 1) := by
  refine profile_through ?_ ?_ <;> rintro x s hx <;> cases x <;> try cases hx
  · exact ⟨Sums.below (.ora _), Functor.map_map .., fun k => Wide.Steady.weigh_below rfl (le_max_left ..)⟩
  · exact ⟨_, Functor.map_map .., fun k => Wide.Steady.weigh_ite (Wide.Steady.weigh_map _ (Wide.Steady.weigh_elim
      (Wide.Steady.weigh_cell (le_max_right ..)) fun _ => trivial)) trivial⟩
  · exact ⟨Sums.below (.ora _), Functor.map_map .., fun k => Wide.Steady.weigh_below rfl (le_max_left ..)⟩
  · exact ⟨pure _, rfl, fun _ => trivial⟩
end Count
open Graupel.Adaptive.After.Steady.Count
theorem profiles : Profiles := fun S E F T N => ⟨profile_front S F T N, profile_imitate S F T N, profile_toSign S E T⟩
theorem fronted : Fronted := fun S _ F T N _ M _ _ _ sends =>
  ⟨(owns_front S F T N 1 0 0 (fun _ => le_rfl) le_rfl sends).own (by rintro (((x | _) | _) | ⟨⟨⟩⟩); exacts [by cases x <;> rfl, le_rfl, le_rfl]) (by omega),
    (owns_front S F T N 0 1 0 (fun _ => le_rfl) le_rfl sends).own (by rintro (((x | _) | _) | ⟨⟨⟩⟩); exacts [by cases x <;> rfl, le_rfl, le_rfl]) (by omega)⟩
theorem imitated : Imitated := fun S _ F n N B m sends => by
  have one (d s g) : Owns (imitate S F n N) (isOra S) (sided (rate (Sums.Call.rate d s g) g) 0) B
      (3 * d + ((37 * d + 256 * s + 3 * g + 17409 * 0) * m + 0)) :=
    let ⟨_, _, h⟩ := funded_imitate S F n N d s g 0
    h.owns sends (by rintro ((x | _) | _) h; exacts [(if_neg h).le, show g ≤ _ by omega, show g ≤ _ by omega])
  exact ⟨(one 1 1 0).own (by rintro (((x | _) | _) | _); exacts [by cases x <;> rfl, le_rfl, le_rfl, le_rfl]) (by omega),
    (one 0 0 1).own (by rintro (((x | _) | _) | _); exacts [by cases x <;> rfl, le_rfl, le_rfl, le_rfl]) (by omega)⟩
theorem paid : Paid := fun S E n B m sends => by
  have one (d s g) : Owns (toSign S E n) (looks S) (sided (rate (Signer.Call.rate d s g) g) 0) B
      (3 * d + ((35 * d + g + 128 * s) * m + 0)) :=
    let ⟨_, _, h⟩ := funded_toSign S E n d s g 0
    h.owns sends (by rintro ((x | _) | _) h; exacts [by cases x <;> first | exact absurd rfl h | rfl, le_rfl, le_rfl])
  exact ⟨(one 1 0 0).own (by
      rintro (((x | _) | _) | _); exacts [by rcases x with _ | _ | _ | _ | _ | _ <;> rfl, le_rfl, le_rfl, le_rfl]) (by omega),
    (one 0 1 1).own (by
      rintro (((x | _) | _) | _); exacts [by rcases x with _ | _ | _ | _ | _ | _ <;> rfl, le_rfl, le_rfl, le_rfl]) (by omega)⟩
attribute [local irreducible] Leaves in
theorem hinted : Hinted := fun S E F T N A i => by
  have none : Key.Hinted none := nofun
  have few (f : Forgery types) : Key.Hinted (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((front S F T N).run A i) :=
    leaves_through (P := fun _ => True) (fun f _ => few f) none (fun _ => leaves_true _) i
  have b (i) : Leaves Key.Hinted ((imitate S F T N).run ((front S F T N).run A) i) := leaves_through (fun _ => id) none a i
  exact leaves_through (fun _ => id) none b i
end Graupel.Adaptive.After.Steady
