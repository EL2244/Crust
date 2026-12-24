import Graupel.Adaptive.Quantum.Proof.After.CountBase
import Graupel.Moves.Quantum.Proof.EdgeBase
import Graupel.Moves.Quantum.Proof.EdgeStep
import Graupel.Proof.Resharing.OutCore
import Quantum.Proof.BaseLaw
/-! # Across resharing, with calls in superposition: the order and the counts of the players' calls -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Edge
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_le costs_ite costs_via costs_serve costs_drawn)
open Graupel.Proof.Text (leaves_then leaves_serve)
open Graupel.Falls (Spent Funded Owns spent_of owns_run)
open Graupel.Adaptive.After (rate spent_via)
open Graupel.Adaptive.After.Steady.Count (funded_staged)
open Graupel.Reshare.AfterKeygen (machines dealing)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} (F : Prims E L kem.CT) (S : Source) (test : Test E) (pass : Keys → Bool)
  (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β) (A : Adversary F S)
attribute [local irreducible] rings

/-! ## The order -/
/-- A call of a machine has the form that Shaped asks. -/
def Fits : Door L kem → Prop | .key s _ x => Shaped s x | _ => True
theorem ordered {p : Prog (Hatch L kem) Hatch.Reply α} : ∀ {C b}, Orderly C b (p.via down) → All Fits (p.via down) → Ordered C b p := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw _ _ ih => exact fun h u y => ih y (h y) (u y)
  | ask x _ ih =>
    intro C b h u
    rcases x with (_ | _ | _ | _ | _) | _
    exacts [⟨h.1, u.1, fun y => ih y (h.2 y) (u.2 y)⟩, fun y => ih y (h y) (u.2 y), ⟨h.1, fun y => ih y (h.2 y) (u.2 y)⟩,
      fun y => ih y (h y) (u.2 y), ⟨h.1, fun y => ih y (h.2 y) (u.2 y)⟩, fun y => ih y (h y) (u.2 y)]
theorem sits_machines (ek t name x s) : Sits s (machines F ek t name x s) :=
  ⟨rfl, by simp only [machines, cores]; split_ifs <;> rintro _ ⟨⟩; rfl, nofun⟩
theorem Sits.knowing {s} {c : Core E L} (h : Sits s c) (ek) : Sits s (knowing F ek c) := ⟨h.seat, h.held, h.runs⟩
theorem sits_update {core : Seat L → Core E L} (h : ∀ s, Sits s (core s)) {i c} (v : Sits i c) (s) : Sits s (update core i c s) := by
  by_cases e : s = i; exacts [by subst e; rwa [update_self], by rw [update_of_ne e]; exact h s]
theorem sits_playing (x) (g : Players F) (h : ∀ s, Sits s (g.core s)) : Leaves (fun r => ∀ s, Sits s (r.2.core s)) (playing F test x g) := by
  rcases x with z | ⟨i, r, x⟩ | i | _ <;> simp only [playing]
  · exact leaves_map _ fun _ => h
  · split_ifs; swap; · exact h
    exact leaves_bind (leaves_true _) fun u _ => leaves_bind (leaves_serve (Outside.leaves_fed (all_step ((h i).knowing F _) r x).2 u) _ _)
      fun y => sits_update h
  · split_ifs; exacts [h, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => h]
  · exact h
theorem fits_players (i) : All Fits ((Moves.players F S test pass fin lost).run A i) := by
  let ok : Door L kem ⊕ Oracles → Prop := Sum.elim Fits fun _ => True
  let Inv : (Moves.players F S test pass fin lost).σ → Prop | .inl _ => True | .inr g => ∀ s, Sits s (g.2.core s)
  have ora (z : Query kem.CT) : All ok (oracles z) := by cases z <;> exact all_call trivial
  refine .map _ (All.serve (ok := ok) (I := fun _ => True) ?_ (fun _ _ _ => leaves_true _) (.next (P := fun y : _ × _ => Inv y.2)
    (.map _ (.map _ (.via (by exact fun _ _ => all_call trivial) (all_true _)))) (leaves_map _ fun _ => trivial) fun y v =>
    .bind ((all_true _).serve (I := Inv) ?_ ?_ _ v) ?_) _ trivial)
  · rintro (x | z) T u -; · exact .map _ (all_call u)
    simp only [keeps]; split; exacts [trivial, fun _ => trivial]
  · rintro ((x | d) | c) (⟨_ | _, g⟩ | ⟨k, g⟩) - u
    iterate 2
      · refine .map _ ?_
        rcases x with z | _ | i | _
        exacts [.map _ (ora z), trivial, all_ite (fun _ => .map _ (all_call trivial)) trivial, trivial]
    · refine .map _ ?_
      rcases x with z | ⟨i, r, x⟩ | i | _
      · exact .map _ (ora z)
      · refine all_ite (fun _ => .bind (fun _ => trivial) fun s => .bind (All.serve (I := fun _ => True) ?_ (fun _ _ _ => leaves_true _)
          ((all_step ((u i).knowing F _) r x).1.fed s) _ trivial) fun _ => trivial) trivial
        rintro (z | x | x) l v -
        exacts [.map _ (all_call trivial), trivial,
          .map _ (all_ite (fun _ => .bind (by split; exacts [all_call trivial, trivial]) fun _ => all_call v) trivial)]
      · exact all_ite (fun _ => .bind (all_call trivial) fun _ => .map _ ((all_true _).via fun z _ => ora z)) trivial
      · trivial
    exacts [trivial, ⟨trivial, fun _ => trivial⟩, trivial, fun _ => trivial, trivial, trivial]
  · rintro ((x | d) | c) (⟨_ | _, g⟩ | ⟨k, g⟩) u
    exacts [leaves_map _ fun _ => trivial, leaves_map _ fun _ => trivial, leaves_then (sits_playing F test x g u) fun _ => id, trivial,
      fun _ => sits_machines F _ _ _ _, u, fun _ => trivial, trivial, u]
  · rintro ⟨f, _ | ⟨_ | _, g⟩⟩
    exacts [trivial, trivial, .via (by exact fun _ _ => all_call trivial) (all_true _)]

/-! ## Pair keys and kept shares -/
theorem finsum_step {ι : Type} {f f' : ι → ℕ} (h : f.support.Finite) (r) (same : ∀ z ≠ r, f' z = f z) :
    f'.support.Finite ∧ ∃ n, ∑ᶠ z, f z = n + f r ∧ ∑ᶠ z, f' z = n + f' r := by
  have sub : f'.support ⊆ (insert r h.toFinset : Finset ι) := fun z m => by
    by_cases e : z = r; exacts [by simp [e], by simpa [e, same z e] using m]
  refine ⟨(finite_toSet _).subset sub, ∑ z ∈ (insert r h.toFinset).erase r, f z, ?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset (s := insert r h.toFinset) _ (by simp), sum_erase_add _ _ (mem_insert_self ..)]
  · rw [finsum_eq_sum_of_support_subset _ sub, ← sum_erase_add _ _ (mem_insert_self ..), sum_congr rfl fun z m => same z (ne_of_mem_erase m)]
theorem funded_costs {I I' Q Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {P : Common.Layer I R α I' R' α'} {w w' Inv φ a b K A}
    (h : Funded P w (sided w' 0) Inv φ a b) (c : ∀ i, Whole.Costs w (A i) K) (i) : Whole.Costs w' (P.run A i) (a + (b + K)) :=
  Falls.costs_run P (fun k s n => Inv s ∧ φ s + k ≤ n) (fun _ _ _ _ l v => ⟨v.1, by omega⟩) (fun x k s n v => h.host x s k n v.1 (by omega))
    (fun y s n v => (h.last y s v.1).mono (by omega)) c i (h.first i _)
theorem costs_serving {w : Door L kem → ℕ} {v : Ask E L kem.CT → ℕ} {s ek} (join : ∀ d m, w (.join d m) = 0)
    (key : ∀ x, w (.key s ek x) ≤ v (.key x)) (h mark x l) : Whole.Costs (sided w 0) (serving F h s ek mark x l) (v x) := by
  rcases x with z | x | x
  exacts [costs_map (costs_call _ (Nat.zero_le _)), trivial, costs_map (costs_ite (fun _ => costs_le (n := 0)
    (by split; exacts [costs_call _ (join ..).le, trivial]) (fun _ => costs_call _ (key x)) (zero_add _).le) trivial)]
variable {F S A} in
/-- Each run pays for its pair keys and its kept share at the request that starts it. -/
theorem calls_players (c : Door L kem → Bool) (f : Seat L → Number → ℕ) (b : Seat L → ℕ) {j : Party} {d u : ℕ}
    (key : ∀ s ek x, Shaped s x → (c (.key s ek x)).toNat ≤ fee (E := E) (f s) (b s) (.key x)) (rest : ∀ x, ¬ (x matches .key ..) → c x = false)
    (cap : ∀ s, ∑ k, f s k + b s ≤ if s.2 = j then d else 0) (h : ∀ x, Law.Calls (isAsked F j) (A x) u) (i) :
    Law.Calls c ((Moves.players F S test pass fin lost).run A i) (d * u) := by
  let w : Move (scheme F) → ℕ | .step s _ x => begins (if s.2 = j then d else 0) x | _ => 0
  let o (g : Players F) (z : Seat L × ℕ) := owed (∑ k, f z.1 k) (b z.1) ((g.core z.1).runs z.2)
  have ora (z : Query kem.CT) : Whole.Costs (sided (c · |>.toNat) 0) (oracles (L := L) z) 0 := by
    rcases z with z | z; exacts [costs_call _ le_rfl, costs_call _ (by simp [rest])]
  have one (x : Door L kem) (u : ¬ (x matches .key ..)) : Whole.Costs (sided (c · |>.toNat) 0) (door x) 0 := costs_call _ (by simp [rest x u])
  have free {γ} {p : Over L kem γ} {P : γ → ℕ → Prop} {k n} (h : Whole.Costs (sided (c · |>.toNat) 0) p 0)
      (l : Leaves (fun y => ∀ m, k ≤ m → P y m) p) (le : k ≤ n) : Spent (sided (c · |>.toNat) 0) p n P :=
    spent_of h l (Nat.zero_le _) fun _ _ v z => v _ (by omega)
  have paid : Funded (Moves.players F S test pass fin lost) (rate w 0) (sided (c · |>.toNat) 0) _ _ 0 0 := funded_staged
    (Inv := fun g => (∀ s, Sits s (g.core s)) ∧ (o g).support.Finite) (φ := fun g => ∑ᶠ z, o g z) (φ₀ := fun _ => 0)
    (fun _ k => free (costs_map (costs_side _ _ fun _ => costs_call _ le_rfl)) (leaves_map _ fun _ _ => id) le_rfl) ?_ ?_
    (fun _ _ k n v => free (costs_map (Whole.costs_sample _)) (leaves_map _ fun _ _ => id) v)
    (fun _ _ k n v => free (costs_map (one (.pick _) nofun)) (leaves_map _ fun _ m z =>
      ⟨⟨sits_machines F _ _ _ _, Set.finite_empty.subset fun _ y => y rfl⟩, (congrArg (· + k) finsum_zero).trans_le z⟩) v)
    fun _ _ _ => costs_side _ _ fun _ => costs_call _ le_rfl
  · refine ((funded_costs paid (fun x => Whole.costs_of_calls (d := d) (h x) ?_) i).mono (by omega)).calls fun _ => le_rfl
    rintro (((_ | ⟨s, _, x | _⟩ | _ | _) | _) | _) <;> try cases x
    any_goals exact Nat.zero_le _
    by_cases e : s.2 = j <;> simp [rate, w, begins, e]
  · rintro x g k n ⟨sits, fin⟩ le
    rcases x with z | ⟨i, r, x⟩ | i | _ <;> simp only [playing]
    · exact free (costs_map (ora z)) (leaves_map _ fun _ _ z => ⟨⟨sits, fin⟩, z⟩) le
    · split_ifs; swap; · exact ⟨⟨sits, fin⟩, (Nat.le_add_right ..).trans le⟩
      generalize (g.roll.after g.log.Corrupt (.inr (told x))).1 = ek
      obtain ⟨m, low, cost, after⟩ := pays_step (f := f i) (b := b i) le_rfl (knowing F ek (g.core i)) r x
      obtain ⟨form, stays⟩ := all_step ((sits i).knowing F ek) r x
      obtain ⟨-, _, now, -⟩ := finsum_step fin (i, r) fun _ _ => rfl
      refine fun s _ => (spent_of (costs_serve (costs_serving F (v := fun | .key y => (c (.key i ek y)).toNat | _ => 0) (by simp [rest])
        (fun _ => le_rfl) _ _) ((form.fed s).costs ((oneDraw_step ..).costs cost s) ?_) _)
        (leaves_serve (Outside.leaves_fed (Out.leaves_and stays after) s) _ _) (low.trans (show o g (i, r) ≤ n by omega))
        fun _ _ v z => And.intro v z).bind fun y n' ⟨⟨v, v', same⟩, z⟩ => ?_
      · rintro (_ | _ | _) v; exacts [le_rfl, le_rfl, key _ _ _ v]
      obtain ⟨fin', rest, was, is⟩ := finsum_step (f' := fun z => owed (∑ k, f z.1 k) (b z.1) ((update g.core i y.1.2 z.1).runs z.2)) fin (i, r)
        fun ⟨i', r'⟩ ne => by
          by_cases e : i' = i
          · subst e; simp only [update_self]; rw [same r' fun e => ne (e ▸ rfl)]; rfl
          · simp only [update_of_ne e]; rfl
      refine ⟨⟨sits_update sits v, fin'⟩, (congrArg (· + k) is).trans_le ?_⟩
      have : begins (∑ k, f i k + b i) x ≤ w (.step i r x) := by
        have := cap i; rcases x with x | _ <;> (try cases x) <;> first | exact this | exact le_rfl
      simp only [update_self]
      change _ ≤ o g (i, r) + _ at v'
      omega
    · split_ifs
      exacts [⟨⟨sits, fin⟩, le⟩, free (costs_add (n := 0) (m := 0) (one (.fall ..) nofun) fun _ => costs_map (costs_side _ _ ora))
        (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ _ z => ⟨⟨sits, fin⟩, z⟩) le]
    · exact ⟨⟨sits, fin⟩, le⟩
  · rintro (z | _ | i | _) g k n le
    exacts [free (costs_map (ora z)) (leaves_map _ fun _ _ => id) le, (Nat.le_add_right ..).trans le,
      free (costs_ite (fun _ => costs_map (one (.fall ..) nofun)) trivial) (leaves_of _ fun _ _ => id) le, le]

/-! ## All calls -/
variable {a : ℕ}
theorem funded_players : ∃ Inv φ, Funded (Moves.players F S test pass fin lost) (rate (fun x => if x.isOracle then a else 44000 * a) a)
    (sided (fun _ => a) 0) Inv φ 0 0 := by
  let Φ (g : Players F) := due (fun s => 27000 * a * (g.past s).length) g.log.Corrupt
  have ora (z : Query kem.CT) : Whole.Costs (sided (fun _ => a) 0) (oracles (L := L) z) a := by
    rcases z with z | z; exacts [costs_call _ (Nat.zero_le _), costs_call _ le_rfl]
  have early (x g) : Whole.Costs (sided (fun _ => a) 0) (waiting F x g) (if x.isOracle then a else 44000 * a) := by
    rcases x with z | _ | i | _
    exacts [costs_map (ora z), trivial, costs_ite (fun _ => costs_map (costs_call _ (show a ≤ 44000 * a by omega))) trivial, trivial]
  suffices ∀ x g, Count.Within (sided (fun _ => a) 0) (playing F test x g) Φ (Φ g + if x.isOracle then a else 44000 * a) from
    ⟨_, _, funded_staged (Inv := fun _ => True) (φ := Φ) (φ₀ := fun _ => 0) (fun _ k => within_of (Φ := fun _ => 0)
      (costs_map (costs_side _ _ fun _ => costs_call _ le_rfl)) (leaves_map _ fun _ => le_rfl) le_rfl k _ le_rfl)
    (fun x g k n _ le => (this x g k n (by omega)).mono fun _ _ v => ⟨trivial, v⟩)
    (fun x g k n le => within_of (Φ := fun _ => 0) (early x g) (leaves_of _ fun _ => le_rfl) le_rfl k n (by omega))
    (fun _ _ k n le _ _ => show 0 + k ≤ n by omega)
    (fun _ _ k n le => ⟨show a ≤ n by omega, fun _ => ⟨trivial, by simp [Φ, due]; show k ≤ n - a; omega⟩⟩)
    fun _ _ _ => costs_side _ _ fun _ => costs_call _ le_rfl⟩
  rintro (z | ⟨i, run, x⟩ | i | _) g
  · exact within_of (costs_map (ora z)) (leaves_map _ fun _ => (add_comm ..).le) (Nat.le_add_left ..)
  all_goals show Count.Within _ _ _ (_ + 44000 * a); simp only [playing]
  · split_ifs; swap; · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
    refine within_of (c := 17000 * a) (costs_drawn fun s => costs_le (m := 0) (costs_serve (w := toll 0 a (2 * a) fun _ => 2 * a)
      (Count.costs_serving F (fun _ _ _ _ _ _ _ _ _ => (two_mul a).ge) (fun _ _ x => by cases x <;> simp [toll] <;> omega) _ _ _ _)
      (tolled_all ..) _) (fun _ => trivial) (by omega))
      (leaves_bind (leaves_true _) fun s _ => leaves_bind (leaves_true _) fun y _ => ?_) (by omega)
    refine (Nat.add_le_add_left (due_grow (fun s => 27000 * a * (g.past s).length) (fun s => 27000 * a * if s = i then 1 else 0) (corrupt_step ..)
      fun j => (congrArg (27000 * a * ·) (length_update g.past i _ j)).trans_le (Nat.mul_add ..).le) _).trans ?_
    simp only [Φ, ← mul_sum, sum_ite_eq', mem_univ, if_true]; omega
  · split_ifs with c; · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
    have := due_fall (fun s => 27000 * a * (g.past s).length) c
    exact within_of (costs_add (costs_call (n := a) _ le_rfl) fun _ => costs_map (costs_via ora (costs_history F _ _)))
      (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by simp only [Φ, corrupt_fall]; omega) (by simp only [Φ]; omega)
  · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
variable {A} in
/-- The players' own calls, where a call to the stores weighs a and a look weighs 1. -/
theorem owns_players (a : ℕ) {M : ℕ} (sends : Sends (isOracle F) A M) :
    Owns (players F S test pass fin lost) (isOracle F) (sided (Sum.elim (fun _ => a) fun _ => 1) 0) A (44000 * a * M) := by
  obtain ⟨Inv, φ, h⟩ := funded_players F S test pass fin lost (a := a)
  obtain ⟨e₁, e₂, e₃⟩ := players_eq F S test pass fin lost
  have lift {γ} {p : Over L kem γ} {n P} (u : Spent (sided (fun _ => a) 0) p n P) :
      Spent (sided (Sum.elim (fun _ => a) fun _ => 1) 0) (p.via up) n P :=
    spent_via (fun | .inl _, _, l => ⟨l, fun _ => rfl⟩ | .inr _, _, l => ⟨l, fun _ => rfl⟩) u
  refine owns_run (fun m s n => Inv s ∧ φ s + 44000 * a * m ≤ n) (fun x m s n hx v => ?_) (fun y _ s _ v => ?_) sends fun i => ?_
  · rw [e₃ x s fun z e => hx (e ▸ rfl)]
    refine lift (h.host x s _ n v.1 (le_trans ?_ v.2))
    rw [Nat.mul_succ, Nat.add_assoc]; refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
    rcases x with (x | _) | _; exacts [(if_neg hx).le, show a ≤ _ by omega, show a ≤ _ by omega]
  · rw [e₂]; exact (lift (spent_of (P := fun _ _ => True) (h.last y s v.1) (leaves_true _) (Nat.zero_le _) fun _ _ _ _ => trivial)).costs
  · rw [e₁]; have := h.first i (44000 * a * M); rw [zero_add] at this; exact lift this
theorem profile_players : (players F S test pass fin lost).Profile (isOracle F) looks (max · 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  rcases z with z | z
  · exact ⟨call (Sum.inr z), by rcases s with s | s <;> rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  · exact ⟨_, rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
theorem played : Played := fun S E L kem F B q d h M n u _ c rel => by
  have count {o : Call F S → Bool} {k} (no : ∀ x, isOracle F x → o x = false) (x) (v : Law.Calls o (B.tree x).skel k) : Law.Calls o (B.shadow x) k := by
    refine Quantum.calls_shadow_skel (c.1.2 x) (fun f z => ?_) v _
    generalize 1 = j at z
    induction f generalizing j with
    | ret => trivial
    | draw => exact z.elim
    | ask y _ ih => exact ⟨by simp [no y z.1], fun r => (Nat.zero_sub _).symm ▸ ih r _ (z.2.2 r)⟩
  have sends : Sends (isOracle F) B.shadow M := fun x => count (fun _ v => by simp [v]) x (c.2 x).1
  have asked (j x) : Law.Calls (isAsked F j) (B.shadow x) u :=
    count (by rintro (((_ | _ | _ | _) | _) | _) v <;> first | rfl | cases v) x ((c.2 x).2.2 j)
  have bounded : Bounded F B.shadow _ M n := fun x => ⟨c.1.calls x, sends x, fun r =>
    count (by rintro (((_ | _ | _ | _) | _) | _) v <;> first | rfl | cases v) x ((c.2 x).2.1 r)⟩
  have e := run_down F S Tamper.Release.Opens (fun κ => decide (Short κ)) (verdict F rel) false B.shadow
  refine ⟨profile_players F S _ _ _ _, (owns_players F S _ _ _ _ 0 sends).own (by rintro ((_ | _) | _) <;> rfl) (by simp), ?_,
    fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨k⟩ := Quantum.nonempty_of_host (fun e (_ : Unit) => e.elim) (rings L kem) ()
    obtain ⟨y⟩ := Quantum.nonempty_of_host (fun z (_ : Unit) => (Oracle.dist z).map (·, ())) (dealing L) ()
    exact ⟨.inl (false, ⟨y.1, y.2, ⟨(y.1.table, k.1), []⟩, k.1, ∅⟩)⟩
  · exact ordered (e i ▸ orderly_players F S _ _ _ _ _ i) (e i ▸ fits_players F S _ _ _ _ _ i)
  · exact (passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_players F S _ _ _ _)).2.1 _ _
      ((owns_players F S _ _ _ _ 1 sends).own (by rintro ((_ | _) | _) <;> simp [sided]) (by omega)) i
  · exact calls_down (e i ▸ (counted_players _ _ _ _ bounded i).2.2.1)
  · exact fun s => calls_down (e i ▸ (counted_players _ _ _ _ bounded i).2.2.2 s)
  · refine fun a b => calls_down (e i ▸ calls_players _ _ _ _ _ (fun s k => if s.2 = a ∧ k.party = b then 1 else 0) (fun _ => 0) (j := a)
      (fun s _ x v => ?_) (fun x v => by cases x <;> first | rfl | exact (v rfl).elim) (fun s => ?_) (asked a) i)
    · cases x <;> try exact le_rfl
      simp only [Door.joins, fee, show _ = s.2 from v]; split_ifs with z <;> simp [z]
    · split_ifs with z <;> simp only [z, true_and, false_and, if_false, sum_const_zero, add_zero, le_refl]
      rw [sum_boole, Nat.cast_id]
      refine (card_le_card (t := {oldNo b, newNo b}) fun k m => ?_).trans card_le_two
      have : k.val % 128 = b.val := congrArg Fin.val (mem_filter.1 m).2
      simp only [mem_insert, mem_singleton, Fin.ext_iff, oldNo, newNo, Fin.val_castAdd, Fin.val_natAdd]; omega
  · refine fun j => calls_down (e i ▸ one_mul u ▸ calls_players _ _ _ _ _ (fun _ _ => 0) (fun s => if s.2 = j then 1 else 0) (j := j)
      (fun s _ x v => ?_) (fun x v => by cases x <;> first | rfl | exact (v rfl).elim) (fun s => by simp) (asked j) i)
    cases x <;> try exact le_rfl
    simp only [Door.keeps, fee]; split_ifs with z <;> simp [z]
end Graupel.Reshare.Moves.Steady.Edge
