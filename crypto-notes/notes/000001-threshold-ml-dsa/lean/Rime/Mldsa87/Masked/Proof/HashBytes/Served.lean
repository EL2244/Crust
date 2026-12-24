import Rime.Mldsa87.Masked.Proof.HashBytes.Clean
import Rime.Mldsa87.Masked.Statement.BytesNumber
import Rime.Mldsa87.Proof.HashBytes.Join
import Rime.Mldsa87.Proof.HashBytes.Laws
open Common.Hop Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
variable {ρ : Row} {W : World ρ.n} {G : Setting} {Q : Type} {R : Q → Type}
theorem few (ρ : Row) (W : World ρ.n) : Few (Masked.signer ρ W) ρ.K := fun g a room x s => by
  cases x <;> simp only [Masked.step] <;> repeat' first
    | exact Nat.zero_le _ | apply leaves_if | apply leaves_after | intro _ | split
  all_goals first
    | exact Nat.zero_le _
    | exact give_le ((List.length_filterMap_le ..).trans (List.length_finRange (n := ρ.K)).le)
theorem served (h : ρ ∈ allowed) {w : Wire (Masked.setting ρ W)} (i : WiredMasked w) : Whole.Served (code w) (Share.work ρ) := by
  obtain ⟨-, b, c, -, d⟩ := row_small ρ h
  exact ⟨sound h i, sizes h i, clean w c (by omega) d i.2.2.short, few_mono (few ρ W) (by unfold Share.work; nlinarith)⟩

theorem via_heads (r : Bytes → Prog Q R Out) (l : List Bytes) :
    (Recorded.heads (call : Bytes → Prog Bytes (fun _ => Out) Out) l).via r = Recorded.heads r l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [Recorded.heads, Hop.via_bind, via_called, Hop.via_pure, ih]
theorem proper_heads {l : List Bytes} (h : ∀ x ∈ l, ¬ Headed x) : Proper (¬ Headed ·) (fun _ o => Headed (B.bytes o))
    (Recorded.heads (call : Bytes → Prog Bytes (fun _ => Out) Out) l) fun _ => True := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact proper_bind (fine_call x (h x (by simp))) fun _ _ => proper_bind (ih fun y m => h y (by simp [m])) fun _ _ => trivial
theorem cost_heads (l : List Bytes) : Keygen.Cost (Recorded.heads (call : Bytes → Prog Bytes (fun _ => Out) Out) l) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact (Keygen.cost_bind (Keygen.cost_call x) fun _ => Keygen.cost_bind ih fun _ => Keygen.cost_pure _).le (by simp; omega)
theorem ending_four (T : Signer G) (E : Notion G) : Ending (Recorded.game T E).last :=
  ending_of (fun k m f => Recorded.verdict E call k m f.ctx f.msg f.first)
    (fun f s => by simp only [Recorded.verdict, Hop.via_bind, via_pointOf, via_heads, Hop.via_pure]; rfl)
    (fun _ _ _ h p => proper_bind (proper_pointOf fine_call h ..) fun _ _ => proper_bind (proper_heads p) fun _ _ => trivial)
    fun _ m _ => (Keygen.cost_bind (Keygen.cost_pointOf (fun _ => Keygen.cost_call _) ..) fun _ =>
      Keygen.cost_bind (cost_heads (Whole.points m)) fun _ => Keygen.cost_pure _).le (by omega)
theorem ending_ends {e : Whole.Last (Masked.signer ρ W)} (h : Ends e) : Ending e := by
  obtain ⟨c, rfl⟩ | rfl := h
  exacts [ending_game c, ending_four _ _]

theorem codes : Codes := fun ρ h W C' ld _ _ _ w _ i => by
  obtain ⟨-, b, c, k₁, d⟩ := row_small ρ h
  refine framed_of (sound h i) (sizes h i) ld C' (b := role w.pre) (fun x n => (framedMasked i.2.2 x n).2) fun k hk => ?_
  refine (or_assoc.2 hk).imp_right fun hk => ?_
  obtain ⟨S⟩ := quorum (G := Masked.setting ρ W) b
  have j : Fin ρ.K := ⟨0, k₁⟩
  have : ∃ x : Masked.Point ρ W, place (sess w.pre) x = k ∧ Sized x ∧ ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64 := by
    obtain ⟨m, _, rfl⟩ : ∃ m < 8, k = sess w.pre + m := ⟨k - sess w.pre, by omega, by omega⟩
    interval_cases m
    exacts [⟨.handle 0, rfl, trivial, nofun⟩, ⟨.token 0 ld 0 0, rfl, trivial, nofun⟩, ⟨.nonce 0 j, rfl, trivial, nofun⟩,
      ⟨.coin 0 0 j, rfl, trivial, nofun⟩, ⟨.mask 0 j, rfl, trivial, nofun⟩, ⟨.commit 0 ld 0, rfl, trivial, nofun⟩,
      ⟨.session 0 (List.replicate 64 0) S 0 0, rfl, trivial, by rintro _ _ _ _ _ ⟨⟩; simp⟩,
      ⟨.challenges 0 fun _ => List.replicate 64 0, rfl, fun _ => by simp, nofun⟩]
  obtain ⟨x, rfl, s, m⟩ := this
  obtain ⟨p, -, e⟩ := (session i.2.2 x).2
  exact ⟨x, p, ⟨s, input_size c (by omega) d i.2.2.short x s m⟩, e⟩
theorem balds : Balds := fun _ h _ _ _ _ _ _ _ _ i => bald_of (sound h i)
  (fun x s => let ⟨u, p⟩ := framedMasked i.2.2 x (not_other s); ⟨_, by omega, p⟩)
  fun x => let ⟨u, p, _, e⟩ := session i.2.2 x; ⟨_, u.1, p, e⟩
end Rime.Mldsa87.MaskedForm.Joined
