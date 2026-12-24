import Graupel.Keygen.Quantum.Joins.Proof.Layers.Opened
import Graupel.Keygen.Quantum.Joins.Proof.Layers.Codes
import Graupel.Keygen.Quantum.Joins.Proof.Layers.Front
/-! # The game of all rounds passes calls -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Whole Links MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Program (rules)
open Links.Counts (both_ways paid reads Rates)
open Links.Joins (face Player)
open Game (net Hashing net_base calls_other hashes_lines reads_lines)
open MoulinUnaided.Joined (via_calls)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q k l : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

/-- The calls of the public oracles, of the further oracles and of the engine's G. -/
def inner : (later J loads F ρ Q).Z ⊕ (X ⊕ Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R) → Bool
  | .inl (.inl (.inl _)) | .inl (.inr _) | .inr (.inl (.inr _)) => true | _ => false
variable {o : (later J loads F ρ Q).Z ⊕ (X ⊕ Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R) → Bool} {m : ℕ}
theorem calls_net (late : ∀ x, ¬ shared (.inl x) → ∀ w, Law.Calls (fun z => o (.inl z)) ((later J loads F ρ Q).answer (.inl x) w) m)
    (early : ∀ s y t, (∀ x, y ≠ .inl (.base x)) → (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) (.inl y) t).Calls o m)
    (further : ∀ z, (o (.inr (.inl (.inl z)))).toNat ≤ m) (s y t) (hy : ¬ mark y) :
    Law.Calls o (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) y t) m := by
  rcases y with (y | y) | z
  · cases y with
    | base x =>
      rw [net_base]; split_ifs with u
      swap; · trivial
      rcases x with x | x
      · exact Law.calls_map.2 (via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (late x hy _))
      · exact nomatch u
    | _ => exact (early _ _ _ (by nofun)).law
  · exact (early _ _ _ (by nofun)).law
  · exact ⟨further z, fun _ => trivial⟩
theorem net_inner (u : ∀ x s, ¬ F.isOracle x → Law.Calls (fun _ => true) ((F.answer x s).via ρ.route) k) (s y t) (hy : ¬ mark y) :
    Law.Calls inner (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) y t) (8960 + k) :=
  calls_net L n (calls_opened follows_later (a := 1) (b := 0) (d := 0) (e := 0) (j := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]; omega) (by omega) fun x g hx => Law.calls_mono (calls_routed (u x g hx)) (Nat.le_add_left ..))
    (fun s y t hy => (calls_other _ _ _ _ _ quiet_entry hy t (hashes_lines ..) (fun _ => id) fun _ => id).mono (by omega))
    (fun _ => Nat.zero_le _) s y t hy
theorem net_other (s y t) (hy : ¬ mark y) :
    Law.Calls (!inner ·) (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) y t) 1280 :=
  calls_net L n (calls_opened follows_later (a := 0) (b := 1) (d := 1) (e := 1) (j := 257) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]) (by omega) fun x g _ => Law.calls_mono (quiet_routed (fun _ => rfl) (fun _ => rfl) _) (Nat.zero_le _))
    (fun s y t hy => calls_other _ _ _ _ _ quiet_entry hy t (reads_lines ..) (fun _ => id) fun _ => id)
    (fun _ => (Bool.toNat_le _).trans (by decide)) s y t hy
variable {φ : F.S → ℕ} in
theorem reach_net (a : Answers F ρ) (store : ∀ y s, φ (F.store y s) ≤ φ s)
    (move : ∀ x s, ¬ F.isOracle x → Law.Spends (fun _ => true) ((F.answer x s).via ρ.route) k fun r _ => φ r.2 ≤ φ s + k) (s y t) :
    Reach (fun r => credit φ r.2.2 ≤ credit φ t.2 + k) (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) y t) := by
  have other (y) (hy : ∀ x, y ≠ .inl (.base x)) : Reach (fun r => credit φ r.2.2 ≤ credit φ t.2 + k)
      (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) (.inl y) t) := by
    refine Law.spends_map.2 ((reach_off (μ := credit φ) (fun x g hx => ?_) (Game.quiet_lines J.wider _ L s hy t.1).law t.2).imp fun _ _ e => le_add_right e)
    rcases x with ((x | _ | ⟨v, e⟩) | x) | x
    exacts [(hx rfl).elim, reach_of fun _ => le_rfl, (reach_up (leaves_enter v e g)).via _, reach_of fun _ => le_rfl, reach_of fun _ => le_rfl]
  rcases y with (y | y) | z
  · cases y with
    | base x =>
      rw [net_base]; split_ifs with u
      swap; · exact Nat.le_add_right ..
      rcases x with x | x
      · exact Law.spends_map.2 (((reach_opened follows_later a store move x t.2).via _).imp fun _ _ e =>
          e.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans (mul_one _).le) _))
      · exact nomatch u
    | _ => exact other _ (by nofun)
  · exact other _ (by nofun)
  · exact ⟨le_rfl, fun _ => Nat.le_add_right ..⟩
attribute [local irreducible] Game.net Program.held Program.unlisted constants
variable {φ : F.S → ℕ} in
theorem reach_host (a : Answers F ρ) (store : ∀ y s, φ (F.store y s) ≤ φ s)
    (move : ∀ x s, ¬ F.isOracle x → Law.Spends (fun _ => true) ((F.answer x s).via ρ.route) k fun r _ => φ r.2 ≤ φ s + k) (s y t) :
    Reach (fun r => credit φ r.2.1.2 ≤ credit φ t.1.2 + k) (host (RX := RX) J loads F ρ Q L n s y t) := by
  unfold host; split
  · obtain ⟨⟨w, g⟩, p⟩ := t
    refine (reach_of ?_).via _
    rw [Links.Joins.Own.host]
    split
    swap; · exact Nat.le_add_right ..
    split
    swap; · exact Nat.le_add_right ..
    refine Quantum.Layers.leaves_ite (fun _ => Quantum.Layers.leaves_after _ fun _ => ?_) (Nat.le_add_right ..)
    show credit φ (ite _ _ _ : _ × Links.Joins.Own.State J loads (F.over ρ) Q).2.1.2 ≤ _
    split_ifs <;> exact Nat.le_add_right ..
  · exact Nat.le_add_right ..
  · split; exacts [Law.spends_map.2 (reach_net L n a store move ..), Nat.le_add_right ..]
  · exact Law.spends_map.2 (reach_net L n a store move ..)
theorem calls_host {c} (base : ∀ s y t, ¬ mark y → Law.Calls o (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) y t) m)
    (tag : ∀ i x, (o (.inr (.inr (i, .inl x)))).toNat ≤ c) (s y t) (hy : ¬ mark y) :
    Law.Calls o (host (RX := RX) J loads F ρ Q L n s y t) (m + N * c) := by
  unfold host; split
  · obtain ⟨⟨w, k⟩, p⟩ := t
    refine via_calls (c := Sum.elim (fun z => o (.inl (.inl z))) fun y => o (.inr y)) (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (Prog.Calls.law ?_)
    rw [Links.Joins.Own.host]
    split
    swap; · trivial
    split
    swap; · trivial
    refine both_ways (P := (Prog.Calls _ · _)) (fun _ => ?_) trivial
    refine (WireKeys.calls_mapM (k := c) (fun _ => Prog.Calls.map ?_) _).bind_le (b := 0) (fun _ => trivial) ?_
    · exact .ite trivial ⟨tag .., fun _ => trivial⟩
    · rw [length_sort]
      exact le_add_left (Nat.mul_le_mul_right _ (card_erase_le.trans (by simp)))
  · trivial
  · split; exacts [Law.calls_map.2 (Law.calls_mono (base _ _ _ nofun) le_self_add), trivial]
  · exact Law.calls_map.2 (Law.calls_mono (base _ _ _ hy) le_self_add)
attribute [local semireducible] Game.net in
theorem host_marked (a : Answers F ρ) (s x t) (hx : mark x) :
    ∃ f, Law.Plain inner f 1 ∧ host (RX := RX) J loads F ρ Q L n s x t = (·, t) <$> f := by
  have base (y) (hy : shared (.inl y)) : ∃ f, Law.Plain inner f 1 ∧ (fun r => (r.1, r.2, t.2)) <$>
      net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) (.inl (.inl (.base (.inl y)))) t.1 = (·, t) <$> f := by
    obtain ⟨f, v, e⟩ := opened_marked (c := fun z => inner (X := X) (.inl z)) follows_later a (fun _ => rfl) (fun _ => rfl) (.inl y) t.1.2 hy
    refine ⟨some <$> f.via fun z => .ask (.inl z) .ret, (_root_.Quantum.plain_map _).2 ?_, ?_⟩
    · rcases plain_one v with ⟨b, rfl⟩ | ⟨z, hz, i, rfl⟩
      exacts [trivial, ⟨hz, one_pos, fun _ => trivial⟩]
    · rw [net_base, if_pos (by rfl), e, via_map, Functor.map_map, Functor.map_map, Functor.map_map]
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ := mark_cases hx
  exacts [base _ hx, base _ hx, ⟨.ask (.inr (.inl (.inr (.inl y)))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
    ⟨.ask (.inr (.inl (.inr (.inr y)))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
attribute [local irreducible] host Program.Fixed.start
theorem calls_last {b s} (u : Law.Calls (fun z => o (.inl z)) (routed loads F Q (F.last b s.2.1.2.1.1.2.2.1)) m) :
    Law.Calls o ((code J loads F ρ Q L n RX).last b s) m :=
  Law.calls_map.2 (via_calls (c := fun z => o (.inl z)) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Law.calls_map.2 u))
theorem code_marked (a : Answers F ρ) : Law.Pointwise mark inner 1 (code J loads F ρ Q L n RX).host := fun x u hx => by
  obtain ⟨f, v, e⟩ := host_marked (RX := RX) L n a u.1 x u.2 hx
  exact ⟨f, v, by simp only [code, e, Functor.map_map]; rfl⟩
theorem pays_code (a : Answers F ρ) :
    Pays (Paced F ρ k l) (coded (code J loads F ρ Q L n RX)) (code J loads F ρ Q L n RX).run mark inner 0 (8960 + 2 * k) l (1280 + N) := by
  refine ⟨run_layerOf _, marked_layerOf (code_marked L n a), fun ⟨φ, zero, store, move, last⟩ A M s => ⟨?_, ?_⟩⟩
  · refine own_mono (own_paced (L := coded (code J loads F ρ Q L n RX)) (B := fun _ => True) (ψ := fun u => credit φ u.2.1.2) (w := 8960 + k) (k := k) (l := l)
      (fun _ => spends_lift (c := inner) (fun _ => rfl) (Law.spends_map.2 (Law.spends_of_calls (Apart.constants_free _).law (Nat.zero_le _)
        fun _ _ _ => ⟨trivial, zero.le.trans (Nat.zero_le _)⟩)))
      (fun x u hx _ => spends_lift (c := inner) (fun _ => rfl) (Law.spends_map.2 ((Spends.and (Law.calls_iff.1 ?_)
        (reach_host L n a store move u.1 x u.2)).imp fun _ _ e => ⟨trivial, e.2⟩)))
      (fun b u _ => calls_lift (c := inner) (fun _ => rfl) (calls_last L n (calls_routed (last b _)))) s) (by ring_nf; rfl)
    exact Law.calls_mono (calls_host L n (c := 0) (net_inner L n fun x g hx => Law.calls_iff.2 ((move x g hx).imp fun _ _ _ => trivial))
      (fun _ _ => le_rfl) _ _ _ hx) (by omega)
  · refine (Hop.owns _ _ _ _ _ _ _ _ _ _ _ A M s).1 (fun _ => True) _ ⟨fun _ => spends_lift (c := (!inner ·)) (fun _ => rfl)
      (Law.spends_map.2 (Law.spends_of_calls (Apart.constants_free _).law (Nat.zero_le _) fun _ _ _ => trivial)),
      fun x u hx _ => spends_lift (c := (!inner ·)) (fun _ => rfl) (Law.spends_map.2 (Law.calls_iff.1 ?_)),
      fun b u _ => calls_lift (c := (!inner ·)) (fun _ => rfl) (calls_last L n ?_)⟩
    · exact Law.calls_mono (calls_host L n (c := 1) (net_other L n) (fun _ _ => le_rfl) _ _ _ hx) (by omega)
    · exact Law.calls_mono (quiet_routed (fun _ => rfl) (fun _ => rfl) _) (Nat.zero_le _)
/-- **The game passes each call in superposition to one oracle.** -/
theorem pays_reading (a : Answers F ρ) : Pays (Paced F ρ k l) (Layers.reading loads F ρ Q L n RX)
    (fun (A : Player J loads (F.over ρ) Q RX) _ => reading L n A) mark (onBelow (onBelow Sum.isLeft)) 0 (8960 + 2 * k) l (1281 + N) := by
  refine (((pays_code (Q := Q) (loads := loads) (RX := RX) L n a).then
    (.renamed (g := outward) (o' := onBelow (onBelow Sum.isLeft)) (w := 0) (m := 1) ?_ ?_ ?_)).congr fun A _ => rfl).mono (by omega) (by omega)
  · rintro (((_ | _ | _) | _) | (_ | _ | ⟨_ | _, _⟩) | _) hx <;> first | cases hx; done | exact ⟨rfl, one_pos, fun _ => trivial⟩
  · rintro (((_ | _ | _) | _) | (_ | _ | _) | _) hx <;> first | exact absurd rfl hx | exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (((_ | _ | _) | _) | (_ | _ | _) | _) hx <;> first | exact absurd rfl hx | exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Quantum.Joins
