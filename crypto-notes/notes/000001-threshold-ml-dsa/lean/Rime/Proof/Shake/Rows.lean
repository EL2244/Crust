import Rime.Proof.Shake.RowsLead
import Rime.Proof.Shake.RowsSolver
open Common.Hop Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Rows
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Shake.Passing
open Rime.Bound (leads_dealt leads_sums leads_many made_key made_sis made_pair made_prf two_le_width row_sizes steps_mark)
variable {ρ : Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
  {S : Coded (code w).L VK σ} {c : ℕ}
theorem over_of (ok : S.Ok c) {I Q α D : Type} {R : Q → Type} {L : Layer (Model.Keys ρ (marked W₀ lab σ))
    (Call.Reply (T := signer ρ (marked W₀ lab σ))) (Forgery (setting ρ (marked W₀ lab σ))) I R α} {o F} {data : L.σ → D} {fits k j j' n}
    (h : Shaped L Call.isOra o data fits k n j' False) (hk : k 1 = j) (hF : ∀ A, F A = L.run A) : Over S c L o F data fits j n := by
  obtain ⟨ans, Inv, a, b, d, -⟩ := h
  have m := (Shaped.comp' tools lasts le_rfl (leads_lift (code w) ok 1) (.comp' tools lasts le_rfl (leads_spots (code w) 1)
    (.comp' tools lasts le_rfl (leads_mat (code w) 1) (.comp' tools lasts le_rfl (leads_down _ 1) (.comp' tools lasts le_rfl
      (leads_bytes (code w) 1) (.comp' tools lasts le_rfl (leads_whole (code w) 1) ⟨ans, Inv, a, b, d, False.elim⟩)))))).mono
    (w' := (ρ.n + 1) * (c + 4) * (j + 2) + 96 * n) (fits' := fun d => Carried ρ.n d.1 ∧ fits d.2.2.2.2.2.2) (le_of_eq (by
      simp only [id, hk, Whole.weight, if_true]
      rw [show max 1 (max (j + 1 + 1) 1) = j + 2 by omega]; ring)) fun _ d => ⟨d.1, d.2.2.2.2.2.2⟩
  obtain ⟨ans', Inv', a', b', d', -⟩ := m
  refine Shaped.solver' (k := j + 2) tools lasts ⟨ans', Inv', a', b', d', False.elim⟩ (fun A => ?_) ?_ False.elim False.elim False.elim
  · rw [hF]
    symm
    iterate 6 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rfl
  · simp only [id, hk, Whole.weight, if_true]; omega
theorem behind : Behind := fun _ _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ ans _ _ Inv _ r s f =>
  over_of ok.toOk (j' := 1) ⟨ans, Inv, r, s, f, False.elim⟩ rfl fun _ => rfl
theorem held : Held := fun ρ hρ W₀ VK σ lab w S c _ ⟨ok, _⟩ C' ld y weak r f => by
  have h := fitMasked hρ f
  have kem := kemShape tools
  have prf := prfShape tools
  have k := two_le_width (setting ρ (marked W₀ lab σ)); have k' : 1 ≤ width (setting ρ (marked W₀ lab σ)) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right (row_sizes ρ hρ).2.2
  refine ⟨fun m i => ?_, fun i => ?_, ?_, ?_⟩
  · have b := (kem _ _ (Model.claim weak) C' ld _ r (fun _ => true) h).2
    refine over_of ok ((Shaped.comp' tools lasts le_rfl (fits := fun _ => True) ⟨_, _, (kem _ _ (Model.claim weak) C' ld _ r _ h).1,
      steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩ (made_pair W₀.kem _ m i 1)).mono (by simp [labour])
      fun _ _ => trivial) rfl fun A => ?_
    rw [tools.composes, tools.composes]
  · obtain ⟨Inv, g, b⟩ := (prf _ _ (Model.claim weak) C' ld _ r (fun _ => true) h).2
    refine over_of ok ((Shaped.comp' tools lasts le_rfl (fits := (·.Fits ld)) ⟨_, _, (prf _ _ (Model.claim weak) C' ld _ r _ h).1,
      steps_mark _ b, steps_mark _ b, g, False.elim⟩ (made_prf W₀.prf i 1)).mono
      (w' := 2 * (labour (marked W₀ lab σ) * (labour (marked W₀ lab σ) + 2)) + 1)
      (by simp only [max_self, labour]; omega) fun _ d => d.1) rfl fun A => ?_
    rw [tools.composes, tools.composes]
  · refine over_of ok ((Shaped.comp' tools lasts k' (leads_dealt tools h r False)
      (.comp' tools lasts k' (leads_sums C' k False) (.comp' tools lasts k' (leads_many C' k False)
        (made_key lasts (Core.Many.frame ρ (marked W₀ lab σ) y.tries) (.claim weak) k False)))).mono (le_of_eq ?_)
          fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) ?_ fun A => ?_
    · simp [Bound.atop, e, Core.Many.frame]
    · simp only [id]; dsimp only [setting] at *; omega
    · symm
      iterate 3 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
      rfl
  · refine over_of ok ((Shaped.comp' tools lasts k' (leads_dealt tools h r False)
      (.comp' tools lasts k' (leads_sums C' k False) (.comp' tools lasts k' (leads_many C' k False)
        (made_sis lasts (Core.Many.frame ρ (marked W₀ lab σ) y.tries) k False)))).mono (le_of_eq ?_)
          fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) ?_ fun A => ?_
    · simp [Bound.atop, e, Core.Many.frame]
    · simp only [id]; dsimp only [setting] at *; omega
    · symm
      iterate 3 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
      rfl

section
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool)
abbrev seen : (Hash ⊕ Rime.Signed × Key) ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ)) → Bool :=
  Sum.elim Sum.isLeft fun _ => true
theorem calls_text (z) : Law.Calls (fun _ => true) (text C z) 30 := by
  cases z
  case a rho => exact calls_add (m := 0) (calls_each (n := 5) fun _ => calls_each (n := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  all_goals exact ⟨by simp, fun _ => trivial⟩
theorem calls_asked {α : Type} {p : Code C.L α} {n} (h : Law.Calls (fun _ => true) p n) : Law.Calls seen (asked C p) n := by
  refine one_mul n ▸ calls_into (b := true) (fun z => ?_) h
  exact And.intro le_rfl fun _ => trivial
structure Most {Q α : Type} {R : Q → Type} (c : Q → Bool) (p : Prog Q R α) (n : ℕ) : Prop where out : Law.Calls c p n
theorem Most.of_eq {Q α : Type} {R : Q → Type} {c : Q → Bool} {p q : Prog Q R α} {n m} (e : p = q) (h : Most c q n) (l : n ≤ m) :
    Most c p m := e ▸ ⟨Law.calls_mono h.out l⟩
theorem pull_cases (z) : pull C z = asked C (text C z) ∨ pull C z = .ask (.inr (.inl z)) .ret := by
  unfold pull; split_ifs; exacts [.inl rfl, .inr rfl]
theorem calls_pull (z) : Most seen (pull C z) 30 :=
  (pull_cases C z).elim (fun e => .of_eq e ⟨calls_asked C (calls_text C z)⟩ le_rfl) fun e =>
    .of_eq (n := 1) e ⟨And.intro le_rfl fun _ => trivial⟩ (by omega)
theorem most_route (x) : Most seen (route C use x) (30 * (Sum.elim (fun _ => false) (fun _ => true) x).toNat) := by
  rcases x with ⟨_, _, _⟩ | e | e | _ | e | z | _
  · exact ⟨trivial⟩
  · exact e.elim
  · exact e.elim
  · exact ⟨trivial⟩
  · exact e.elim
  · have e : route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by
      generalize h : pull C z = u; unfold route; exact h
    exact .of_eq e (calls_pull C z) (le_of_eq rfl)
  · exact ⟨And.intro (show 1 ≤ 30 by omega) fun _ => trivial⟩
theorem calls_route (x) : Law.Calls seen (route C use x) (30 * (Sum.elim (fun _ => false) (fun _ => true) x).toNat) :=
  (most_route C use x).out
end
theorem made_forger (hρ : ρ ∈ allowed) (ok : S.Ok c) {C' : PieceSet (setting ρ (marked W₀ lab σ))} {ld} (f : Bound.Fit C' ld) (use i) :
    Shaped (forger (code w) S use i) Plan.onHash Sum.isLeft (fun _ => ()) (fun _ => True) id
      (720 * labour (marked W₀ lab σ) + ρ.n * c) 1 False := by
  obtain ⟨a, b, -⟩ := Shell.eufShape _ _ C' ld _ (fitMasked hρ f)
  obtain ⟨_, Inv, -, s, -⟩ := (Shaped.comp' tools lasts le_rfl (leads_down _ 1) (.comp' tools lasts le_rfl (leads_bytes (code w) 1)
    (.comp' tools lasts le_rfl (leads_whole (code w) 1) (.comp' tools lasts le_rfl (leads_recs use 1)
      (fits' := fun _ => True) ⟨_, _, a, b, fun _ _ => trivial, False.elim⟩)))).mono
    (w' := 24 * labour (marked W₀ lab σ)) (fits' := fun _ => True) (le_of_eq (by simp only [labour]; ring)) fun _ _ => trivial
  have n : c ≤ ρ.n * c := Nat.le_mul_of_pos_left c ((row_sizes ρ hρ).1.trans (row_sizes ρ hρ).2.1)
  have e : 30 * (24 * labour (marked W₀ lab σ)) = 720 * labour (marked W₀ lab σ) := by ring
  refine ⟨fun _ => fun
      | .inl (.inl z) => .ask (.inl (.inl z)) .ret
      | .inl (.inr y) => Prod.fst <$> (forger (code w) S use i).host (.inl (.inr y)) (0, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩,
          (), (), none, (Shell.begin fun _ => lab 0).2)
      | .inr _ => .ret none, fun t => Inv t.2, ⟨?_, ?_⟩, ⟨fun vk => ?_, ?_, fun a t h => ?_⟩, fun _ _ => trivial, False.elim⟩
  · rintro t ((z | y) | y) h
    · rfl
    all_goals cases h
  · rintro t ((z | y) | y) k h
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
    all_goals cases h
  · refine fun xi _ => Law.spends_bind.2 (Law.spends_bind.2 (Law.spends_of_calls (calls_asked _ (calls_each (n := c) fun j => ?_))
      (Nat.le_add_left ..) fun vks m l => s.first fun j => vks j.1))
    split_ifs
    exacts [trivial, ok.costs.1 _]
  · rintro ((z | y) | ⟨j, y, rnd⟩) t u h
    · exact (u rfl).elim
    · exact Law.spends_map.2 (spends_mono (spends_via (calls_route _ use) (s.host (.inr y) t.2 nofun h)) (by omega))
    · simp only [forger]
      split_ifs
      · exact ⟨Nat.zero_le _, fun _ => h⟩
      · exact h
      · exact Law.spends_map.2 (Law.spends_of_calls (calls_asked _ (ok.costs.2.1 ..)) (by omega) fun _ _ _ => h)
  · exact Law.calls_map.2 (Law.calls_mono (calls_via (s.last a t.2 h) (calls_route _ use)) (by omega))
theorem made_both (hρ : ρ ∈ allowed) (ok : S.Ok c) {C' : PieceSet (setting ρ (marked W₀ lab σ))} {ld} (f : Bound.Fit C' ld) (use i) :
    Shaped ((marker (code w) S).comp (forger (code w) S use i)) Sum.isLeft Sum.isLeft (fun _ => ((), ())) (fun _ => True) id
      (ρ.n * (c + 3) + 3 + 3 * (720 * labour (marked W₀ lab σ) + ρ.n * c)) 1 False :=
  (Shaped.comp' tools lasts le_rfl (leads_marker (code w) ok 1) (made_forger hρ ok f use i)).mono (le_of_eq (by simp)) fun _ _ => trivial
theorem forger_row : Forger := fun _ hρ _ _ _ _ _ _ _ _ ok _ _ f use i =>
  (made_both hρ ok.toOk f use i).solver' tools lasts (fun A => by rw [tools.composes]) rfl False.elim False.elim False.elim
theorem usual : Usual := fun ρ hρ W₀ VK σ lab w S c _ ok C' ld f use i => by
  obtain ⟨_, Inv, -, s, -⟩ := made_both hρ ok.toOk f use i
  let s₀ : ((marker (code w) S).comp (forger (code w) S use i)).σ := (⟨fun _ => none, none, []⟩, 0,
    ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin fun _ => lab 0).2)
  refine solver_of (c := (max · 2)) tools ⟨fun _ x => Prod.fst <$> ((marker (code w) S).comp (forger (code w) S use i)).host x s₀, Inv,
    ⟨?_, ?_⟩, s, fun _ _ => trivial, fun _ => Bound.added_of lasts one_le_two fun G _ code => ⟨fun z => code _, fun _ _ u => u, ?_⟩⟩
    (fun A => by rw [tools.composes]) rfl (fun _ => le_rfl) fun _ => by decide
  · rintro t (z | y) h
    · rfl
    · cases h
  · rintro t (z | y) k h
    · exact And.intro rfl (And.intro (Nat.le_max_left k 2) fun _ => trivial)
    · cases h
  · rintro t (z | y) h
    · exact .inl ⟨.inl z, id, rfl, rfl, fun _ => rfl⟩
    · cases h
theorem claims : Claims := ⟨forger_row, usual, behind, held⟩
end Rime.Shake.Rows
