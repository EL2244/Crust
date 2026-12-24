import Rime.Proof.Identity.Game.ShakeRowSpec
import Rime.Proof.Shake.Rows
open Common.Hop Rime.Bound Rime.Identity Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Shake.Passing Rime.Shake.Rows
open Rime.Bound (row_sizes)
variable {ρ : Rime.Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
  {S : Coded (code w).L VK σ} {c : ℕ}
section
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (m : ℕ)
theorem fresh_one {G : Setting} {T : Signer G} (z) : Law.Calls (fun _ => true) (Identity.fresh (T := T) m z) 1 := by
  unfold Identity.fresh; split <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact fun _ _ => trivial
theorem routed_cases (x) : routed C use m x = route C use x ∨ ∃ z, ∃ _ : x = .inr (.inr (.inr (.inr (.inr z)))),
    HEq (routed C use m x) ((Identity.fresh m z).via fun z => route C use (.inr (.inr (.inr (.inr (.inr z))))))  := by
  rcases x with _ | e | e | _ | e | z
  iterate 5 exact .inl rfl
  exact .inr ⟨z, rfl, .rfl⟩
theorem calls_routed (x) : Law.Calls Rows.seen (routed C use m x) (30 * (Sum.elim (fun _ => false) (fun _ => true) x).toNat) := by
  rcases routed_cases C use m x with e | ⟨z, rfl, e⟩
  · exact e ▸ calls_route C use x
  · exact eq_of_heq e ▸ calls_via (k := 30) (fresh_one m z) fun z => calls_route C use _
abbrev asks : (Hash ⊕ Rime.Signed × Key) ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ)) → Bool :=
  onBelow (!Sum.isLeft ·)
theorem asks_asked {α : Type} (p : Code C.L α) : Keygen.Asks (asks · = false) (asked C p) := by
  refine Keygen.asks_via (fun z => ?_) p
  exact And.intro rfl fun _ => trivial
theorem calls_none {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} (h : Keygen.Asks (c · = false) p) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2 r)⟩
structure Clear {Q α : Type} {R : Q → Type} (c : Q → Prop) (p : Prog Q R α) : Prop where out : Keygen.Asks c p
theorem Clear.of_eq {Q α : Type} {R : Q → Type} {c : Q → Prop} {p q : Prog Q R α} (e : p = q) (h : Clear c q) : Clear c p := e ▸ h
theorem clear_pull (z) : Clear (asks · = false) (pull C z) :=
  (pull_cases C z).elim (fun u => .of_eq u ⟨asks_asked C _⟩) fun u => .of_eq u ⟨And.intro rfl fun _ => trivial⟩
theorem clear_route (x) : Clear (asks · = false) (route C use x) := by
  rcases x with ⟨_, _, _⟩ | e | e | _ | e | z | _
  · exact ⟨trivial⟩
  · exact e.elim
  · exact e.elim
  · exact ⟨trivial⟩
  · exact e.elim
  · have e : route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by
      generalize h : pull C z = u; unfold route; exact h
    exact .of_eq e (clear_pull C z)
  · exact ⟨And.intro rfl fun _ => trivial⟩
theorem asks_route (x) : Keygen.Asks (asks · = false) (route C use x) := (clear_route C use x).out
theorem asks_routed (x) : Keygen.Asks (asks · = false) (routed C use m x) := by
  rcases routed_cases C use m x with e | ⟨z, rfl, e⟩
  · exact e ▸ asks_route C use x
  · exact eq_of_heq e ▸ Keygen.asks_via (fun z => asks_route C use _) _
theorem spends_none {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {P : α → Prop} {n k} {c' : Q → Bool}
    (h : Keygen.Asks (c · = false) p) (s : Law.Spends c' p k fun a _ => P a) : Law.Spends c p n fun a _ => P a := by
  induction p generalizing k n with
  | ret a => exact s
  | draw q f ih => exact fun b hb => ih b (h b) (s b hb)
  | ask x f ih => exact ⟨by simp [h.1], fun r => ih r (h.2 r) (s.2 r)⟩
end
theorem leads_forger (hρ : ρ ∈ allowed) (ok : S.Ok c) {C' : PieceSet (setting ρ (marked W₀ lab σ))} {ld} (f : Bound.Fit C' ld) (use i) :
    ShapedAbove (forger (code w) S use i) Plan.onHash Sum.isLeft (fun _ => ()) (fun _ => True) id
      (720 * labour (marked W₀ lab σ) + ρ.n * c) 1 1 False := by
  obtain ⟨a, b, -⟩ := Shell.eufShape _ _ C' ld _ (fitMasked hρ f)
  obtain ⟨_, Inv, -, s, -⟩ := (Shaped.comp' tools lasts le_rfl (leads_down _ 1) (.comp' tools lasts le_rfl (leads_bytes (code w) 1)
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
    · exact Law.calls_map.2 (Law.calls_mono (calls_via (s.last a t.2 h) (calls_route _ use)) (by omega))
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
theorem made_strip (L : ℕ) (VK : Type) (d : σ) :
    Shaped (strip L VK d) Sum.isLeft Sum.isLeft (fun _ => ()) (fun _ => True) id 0 1 False := by
  refine ⟨fun _ => fun | .inl z => .ask (.inl (.inl z)) .ret | .inr _ => .ret none, fun _ => True, ⟨?_, ?_⟩,
    ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  · rintro t (z | y) h
    · rfl
    · cases h
  · rintro t (z | y) k h
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
    · cases h
  · rintro (z | ⟨y, r⟩) t u _
    · exact (u rfl).elim
    · simp only [strip]; split_ifs
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem row : Row := fun _ hρ _ _ _ _ _ _ _ _ ok _ _ f use i d =>
  ((Shaped.comp' tools lasts le_rfl (leads_marker (code _) ok.toOk 1) (Shaped.comp' tools lasts le_rfl (leads_forger hρ ok.toOk f use i)
    (made_strip _ _ d))).mono (le_of_eq (by simp)) fun _ _ => trivial).solver' tools lasts
    (fun A => by rw [tools.composes, tools.composes]) rfl False.elim False.elim False.elim
end Rime.Shake.Identity
