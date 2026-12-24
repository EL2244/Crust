import Rime.Proof.Identity.Game.ShakeRow
import Rime.Reasons.Proof.Shake.Rows
import Rime.Reasons.Statement.Shake.IdentityRow
open Common.Hop Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Shake.Passing Rime.Shake.Rows
open Rime.Bound (row_sizes)
variable {ρ : Rime.Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
  {S : Coded (code w).L VK σ} {c : ℕ}
section
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (m : ℕ)
namespace Shown
theorem routed_cases (x) : routed C use m x = Shown.route C use x ∨ ∃ z, ∃ _ : x = .inr (.inr (.inr (.inr (.inr z)))),
    HEq (routed C use m x) ((Identity.fresh m z).via fun z => Shown.route C use (.inr (.inr (.inr (.inr (.inr z))))))  := by
  rcases x with _ | e | e | _ | e | z
  iterate 5 exact .inl rfl
  exact .inr ⟨z, rfl, .rfl⟩
theorem calls_routed (x) : Law.Calls Rows.seen (routed C use m x) (30 * (Sum.elim (fun _ => false) (fun _ => true) x).toNat) := by
  rcases routed_cases C use m x with e | ⟨z, rfl, e⟩
  · exact e ▸ Shake.Rows.Shown.calls_route C use x
  · exact eq_of_heq e ▸ calls_via (k := 30) (fresh_one m z) fun z => Shake.Rows.Shown.calls_route C use _
theorem clear_route (x) : Clear (asks · = false) (Shown.route C use x) := by
  rcases x with ⟨_, _, _⟩ | e | e | _ | e | z | _
  · exact ⟨trivial⟩
  · exact e.elim
  · exact e.elim
  · exact ⟨trivial⟩
  · exact e.elim
  · have e : Shown.route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by
      generalize h : pull C z = u; unfold Shown.route; exact h
    exact .of_eq e (clear_pull C z)
  · exact ⟨And.intro rfl fun _ => trivial⟩
theorem asks_route (x) : Keygen.Asks (asks · = false) (Shown.route C use x) := (clear_route C use x).out
theorem asks_routed (x) : Keygen.Asks (asks · = false) (routed C use m x) := by
  rcases routed_cases C use m x with e | ⟨z, rfl, e⟩
  · exact e ▸ asks_route C use x
  · exact eq_of_heq e ▸ Keygen.asks_via (fun z => asks_route C use _) _
end Shown
end
namespace Shown
theorem leads_forger (hρ : ρ ∈ allowed) (ok : S.Ok c) {C' : PieceSet (setting ρ (marked W₀ lab σ))} {ld} (f : Bound.Fit C' ld) (use i) :
    ShapedAbove (forger (code w) S use i) Plan.onHash Sum.isLeft (fun _ => ()) (fun _ => True) id
      (720 * labour (marked W₀ lab σ) + ρ.n * c) 1 1 False := by
  obtain ⟨a, b, -⟩ := Shell.eufShape _ _ C' ld _ (fitMasked hρ f)
  obtain ⟨_, Inv, -, s, -⟩ := (Shaped.comp' tools lasts le_rfl (Shake.Rows.Shown.leads_down _ 1) (.comp' tools lasts le_rfl (leads_bytes (code w) 1)
    (.comp' tools lasts le_rfl (leads_whole (code w) 1) (.comp' tools lasts le_rfl (leads_recs use 1)
      (fits' := fun _ => True) ⟨_, _, a, b, fun _ _ => trivial, False.elim⟩)))).mono
    (w' := 24 * labour (marked W₀ lab σ)) (fits' := fun _ => True) (le_of_eq (by simp only [labour]; ring)) fun _ _ => trivial
  have n : c ≤ ρ.n * c := Nat.le_mul_of_pos_left c ((row_sizes ρ hρ).1.trans (row_sizes ρ hρ).2.1)
  have e : 30 * (24 * labour (marked W₀ lab σ)) = 720 * labour (marked W₀ lab σ) := by ring
  have st : (forger (code w) S use i).Steps Plan.onHash (Sum.elim Sum.isLeft fun _ => true) (fun t => Inv t.2)
      (720 * labour (marked W₀ lab σ) + ρ.n * c) := by
    refine ⟨fun vk => ?_, ?_, fun a t h => ?_⟩
    · refine fun xi _ => Law.spends_bind.2 (Law.spends_bind.2 (Law.spends_of_calls (calls_asked _ (calls_each (n := c) fun j => ?_))
        (Nat.le_add_left ..) fun vks m l => s.first fun j => vks j.1))
      split_ifs
      exacts [trivial, ok.costs.1 _]
    · rintro ((z | y) | ⟨j, y, rnd⟩) t u h
      · exact (u rfl).elim
      · exact Law.spends_map.2 (spends_mono (spends_via (calls_routed _ use _) (s.host (.inr y) t.2 nofun h)) (by omega))
      · simp only [forger]
        split_ifs
        · exact ⟨Nat.zero_le _, fun _ => h⟩
        · exact h
        · exact Law.spends_map.2 (Law.spends_of_calls (calls_asked _ (n := c) fun r _ => ok.costs.2.1 ..) (by omega) fun _ _ _ => h)
    · exact Law.calls_map.2 (Law.calls_mono (calls_via (s.last a t.2 h) (Shake.Rows.Shown.calls_route _ use)) (by omega))
  refine ⟨fun _ => fun
      | .inl (.inl z) => .ask (.inl (.inl z)) .ret
      | .inl (.inr y) => Prod.fst <$> (forger (code w) S use i).host (.inl (.inr y)) (0, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩,
          (), (), none, (Shell.begin fun _ => lab 0).2)
      | .inr _ => .ret none, fun t => Inv t.2, ⟨?_, ?_⟩, st, ⟨fun vk => spends_none ?_ (st.first vk), ?_, fun a t h => ?_⟩,
    fun _ _ => trivial, False.elim⟩
  · rintro t ((z | y) | y) h
    · rfl
    all_goals cases h
  · rintro t ((z | y) | y) k h
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
    all_goals cases h
  · intro xi
    exact Keygen.asks_bind (p := asked (code w) _) (asks_asked _ _) fun _ => trivial
  · rintro ((z | y) | ⟨j, y, rnd⟩) t u h
    · exact (u rfl).elim
    · exact spends_none (Keygen.asks_bind (Keygen.asks_via (asks_routed _ use _) _) fun _ => trivial) (st.host (.inl (.inr y)) t u h)
    · simp only [forger]
      split_ifs
      · exact ⟨le_rfl, fun _ => h⟩
      · exact h
      · exact Law.spends_map.2 (Law.spends_of_calls (calls_none (asks_asked _ _)) zero_le_one fun _ _ _ => h)
  · exact Law.calls_mono (calls_none (Keygen.asks_bind (Keygen.asks_via (asks_route _ use) _) fun _ => trivial)) zero_le_one
theorem row : Shown.Row := fun _ hρ _ _ _ _ _ _ _ _ ok _ _ f use i d =>
  ((Shaped.comp' tools lasts le_rfl (Shake.Rows.Shown.leads_marker (code _) ok.toOk 1) (Shaped.comp' tools lasts le_rfl (leads_forger hρ ok.toOk f use i)
    (made_strip _ _ d))).mono (le_of_eq (by simp)) fun _ _ => trivial).solver' tools lasts
    (fun A => by rw [tools.composes, tools.composes]) rfl False.elim False.elim False.elim
end Shown
end Rime.Shake.Identity
