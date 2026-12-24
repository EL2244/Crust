import Rime.Mldsa87.Proof.HashBytes.CtlSpec
import Rime.Mldsa87.Proof.HashBytes.One
import Rime.Mldsa87.Proof.HashBytes.OrderSize
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Shared.Games Common Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T}
theorem read_law (S : C.Sound) (z : Ora T) (h : ∀ rho, z ≠ .a rho) : (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law := by
  rw [← S.law z h, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, S.fill z _ _ h]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
theorem fill_read (S : C.Sound) (z : Ora T) (h : ∀ rho, z ≠ .a rho) (o : B C.L) : C.fill z (C.reading (stream o) z) o = o := by
  have m : o ∈ (unif (B C.L)).support := PMF.mem_support_uniformOfFintype o
  rw [← S.law z h] at m
  obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [S.fill z a r h]
  funext i
  simp only [Coding.fill, List.getD_eq_getElem?_getD]
  cases (C.packing z a)[i.val]? <;> rfl
def sample (i : Party G) (P : PieceSet G) : List (Point G) := let vk := (G.W.identity.gen 0).1; let ek := (G.W.kem.gen 0).1
  [.identity 0, .description ⟨[], fun _ => vk⟩, .run 0 0 0, .draw 0 0 .nonce, .entry (.four none), .round 0 0 0 0, .view 0 0 [] [],
    .pair 0 0 0 0 (G.W.kem.enc ek 0).1, .pad 0, .tag 0 [], .give 0, .group 0 0 0,
    .publicValues ⟨0, 0, fun j => (0, List.replicate (if G.pairs then (above j).length else 0) 0, if G.pairs then none else some vk), 0⟩,
    .mac 0 0 0 [], .box 0 0, .certify 0 0 ([], 0), .id 0, .piece 0 P 0, .pieceKey 0 0 P, .dealDraw 0 .coin, .rootKey 0, .coin 0 i 0,
    .dealDigest 0 i i [], .rho 0 0, .pairKey 0, .image 0 i 0]
theorem tagged (i : Party G) (P : PieceSet G) (b k : ℕ) (h : k < 16 ∨ b ≤ k ∧ k < b + 10) : ∃ x : Point G, Small x ∧ no b x = k := by
  have s : ∀ x ∈ sample i P, Small x := by
    simp only [sample, List.forall_mem_cons, Small, List.not_mem_nil, false_imp_iff, implies_true, List.length_nil]
    refine ⟨trivial, by omega, trivial, trivial, trivial, by omega, by omega, by omega, trivial, by omega, trivial, trivial,
      fun j => ⟨by simp, by cases G.pairs <;> simp⟩, by omega, trivial, by omega, trivial, trivial, trivial, trivial, trivial,
      trivial, by omega, trivial, trivial, trivial, trivial⟩
  have m : k ∈ (sample i P).map (no b) := by simp only [sample, List.map, no, List.mem_cons]; omega
  obtain ⟨x, hx, e⟩ := List.mem_map.1 m
  exact ⟨x, s x hx, e⟩
theorem small_ne {x : Point G} (h : Small x) (z) : x ≠ .other z := by rintro rfl; exact h
theorem quorum (h : G.t ≤ G.n) : Nonempty (SignerSet G) :=
  let ⟨S, _, e⟩ := exists_subset_card_eq (s := (univ : Finset (Party G))) (n := G.t) (by simpa); ⟨⟨S, e⟩⟩
theorem framed_of (S : C.Sound) (z : Sizes C.w) (i : Party G) (P : PieceSet G) {b : ℕ}
    (key : ∀ x, (∀ y, x ≠ .other y) → ∃ p, input C.w x = frame (head (no b x)) p) {ok : ℕ → Prop}
    (session : ∀ k, ok k → (k < 16 ∨ b ≤ k ∧ k < b + 10) ∨ ∃ x p, C.Own (.s x) ∧ C.input x = frame (head k) p) : Wide.Framed C ok := by
  refine ⟨S.one, fun y h => ⟨read_law S y h, fill_read S y h⟩, fun k hk => ?_⟩
  rcases session k hk with h | ⟨x, p, o, e⟩
  · obtain ⟨x, s, rfl⟩ := tagged i P b k h
    obtain ⟨p, e⟩ := key x (small_ne s)
    exact ⟨.h x, p, ⟨small_sized s, small_length z s⟩, e⟩
  · exact ⟨.s x, p, o, e⟩
theorem sub_apart : ∀ k < 71, padded (head k) ≠ padded "rime/keygen/sub" := by decide +kernel
theorem bald_of (S : C.Sound) (key : ∀ x, Sized x → ∃ k < 71, ∃ p, input C.w x = frame (head k) p)
    (session : ∀ x, ∃ k < 71, ∃ p, C.input x = frame (head k) p) : Wide.Bald C := by
  refine ⟨fun s hs => (good_bare S (not_headed_short (tags_length s hs).le)).resolve_left nofun, ?_⟩
  have l : (padded "rime/keygen/sub").length = 64 := by decide +kernel
  have n : ¬ ∃ z, C.Own z ∧ C.code z = padded "rime/keygen/sub" ++ [0] := by
    have k {y : Bytes} (h : ∃ k < 71, ∃ p, y = frame (head k) p) : y ≠ padded "rime/keygen/sub" ++ [0] := by
      obtain ⟨k, hk, p, rfl⟩ := h
      exact fun e => sub_apart k hk (List.append_inj (frame_eq .. ▸ e) ((heads_apart k hk).1.trans l.symm)).1
    rintro ⟨x | _ | x | _, o, e⟩
    exacts [k (key x o.1) e, o.elim, k (session x) e, o.elim]
  rw [Coding.sort, dif_neg n, if_pos ⟨⟨by rw [List.length_append, l]; decide, .inr (by rw [← l, List.take_left])⟩, n⟩]
theorem _root_.Rime.Mldsa87.Wide.shared : Wide.Shared := fun _ _ _ _ => ⟨_, _, rfl, rfl⟩
theorem _root_.Rime.Mldsa87.Wide.needsSizes : Wide.NeedsSizes := Encoding.needsSizes
theorem _root_.Rime.Mldsa87.Wide.halves : Wide.Halves := by unfold Wide.Halves; decide +kernel
end Rime.Mldsa87.Whole
