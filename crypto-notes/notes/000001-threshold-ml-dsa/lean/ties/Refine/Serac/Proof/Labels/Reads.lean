import Refine.Serac.Statement.Labels
/-! # Each message reads the layer keys in its own streams alone -/
noncomputable section
namespace Refine.Serac.Proof.Trails
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads)
open Common (Bytes)

theorem foldlM_congr {α β : Type} {f g : β → α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b, f b a = g b a) → ∀ b, l.foldlM f b = l.foldlM g b
  | [], _, _ => rfl
  | a :: l, h, b => by
    rw [List.foldlM_cons, List.foldlM_cons, h a (.head _)]
    exact congrArg _ (funext (foldlM_congr fun x m => h x (.tail _ m)))
theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_congr fun x m => h x (.tail _ m)]

variable {sh : key.Share} {k : List Bytes} {S : ℕ} {d : Bytes} {τ τ' : Streams}
/-! ## The messages are those on the streams of the layer keys -/
theorem tape_eq (label i l) : (padsOf sh k S d).tape label i l = streams k l (numbered sh d l label i) := by
  simp only [Pads.tape, padsOf, streams, numbered, List.append_assoc]
theorem pair_eq (label l) : pairTape sh k d label l = streams k l (plain sh d l label) := by
  simp only [pairTape, streams, plain, List.append_assoc]
theorem top_eq (a) : topMessage sh k S d a = OnStreams.top sh (streams k) S d a := by simp only [topMessage, topPad, tape_eq]; rfl
theorem stage_eq (s rest) : stageMessage sh k S d s rest = OnStreams.stage sh (streams k) S d s rest := by simp only [stageMessage, tape_eq]; rfl
theorem mask_eq (x) : maskMessage sh k S d x = OnStreams.mask sh (streams k) S d x := by simp only [maskMessage, tape_eq]; rfl
theorem tag_eq (c a) : tagTerms sh k S d c a = OnStreams.tag sh (streams k) S d c a := by funext v; simp only [tagTerms, tape_eq]; rfl
theorem tags_eq (c a) : tagsMessage sh k S d c a = OnStreams.tags sh (streams k) S d c a := by simp only [tagsMessage, tag_eq]; rfl
theorem release_eq (s a rest point κ σ) : releaseMessage sh k S d s a rest point κ σ = OnStreams.release sh (streams k) S d s a rest point κ σ := by
  simp only [releaseMessage, tape_eq]; rfl
theorem among_eq (a b x) : among sh k d S a b x = OnStreams.among sh (streams k) S d a b x := by simp only [among, pair_eq]; rfl
theorem seal_eq (n b) : sealMessage sh k S d n b = OnStreams.seal sh (streams k) S d n b := rfl
theorem open_eq {κ : items.Kit} (h : κ.signers.val = S) (kit nonce c D β u) :
    openMessage sh k κ kit d nonce c D β u = OnStreams.opens sh (streams k) (hands sh k S) S d κ kit nonce c D β u := by
  subst h; simp only [openMessage, among_eq]; rfl
theorem answer_eq {κ : items.Kit} (h : κ.signers.val = S) (kit reply e z) :
    answerMessage sh k κ kit d reply e z = OnStreams.answer sh (streams k) (hands sh k S) S d κ kit reply e z := by
  subst h; simp only [answerMessage, among_eq, pair_eq]; rfl

/-! ## Each message reads its own streams alone -/
/-- Both families give one stream on this input, with each other signer. -/
def Same (sh : key.Share) (S : ℕ) (τ τ' : Streams) (u : ℕ → Query) : Prop := ∀ l ∈ (OnStreams.pairs sh S).others, τ l (u l) = τ' l (u l)
open OnStreams
theorem top_congr (h : Same sh S τ τ' (numbered sh d · "serac/top" 0)) (a) : top sh τ S d a = top sh τ' S d a := by
  refine List.flatMap_congr fun x _ => congrArg (fun n => le _ (n % _)) (List.foldl_ext _ _ _ fun n l m => ?_)
  simp only [h l m]
theorem stage_congr {s} (h : Same sh S τ τ' (numbered sh d · "serac/stage" s)) (rest) : stage sh τ S d s rest = stage sh τ' S d s rest :=
  congrArg (Option.map _) (foldlM_congr (fun l m v => by simp only [h l m]) _)
theorem mask_congr (h : Same sh S τ τ' (numbered sh d · "serac/mask" 0)) (x) : mask sh τ S d x = mask sh τ' S d x :=
  congrArg (Option.map _) (foldlM_congr (fun l m v => by simp only [h l m]) _)
theorem tags_congr (h : ∀ v ∈ (listed S).insert sh.me.val, Same sh S τ τ' (numbered sh d · "serac/tag" v)) (c a) :
    tags sh τ S d c a = tags sh τ' S d c a := by
  have one (v) (hv : v ∈ (listed S).insert sh.me.val) : tag sh τ S d c a v = tag sh τ' S d c a v :=
    foldlM_congr (fun l m x => by simp only [h v hv l m]) _
  unfold tags
  rw [one _ (List.mem_insert_self ..), mapM_congr (l := (pairs sh S).others) fun v m => one v (List.mem_insert_of_mem (List.mem_filter.1 m).1)]
theorem release_congr (h : Same sh S τ τ' (numbered sh d · "serac/release-pad" 0)) (h' : Same sh S τ τ' (numbered sh d · "serac/response" 0))
    (s a rest point κ σ) : release sh τ S d s a rest point κ σ = release sh τ' S d s a rest point κ σ := by
  have a (x) : (pairs sh S).others.foldlM (fun x l => (List.mapM (padFour (τ l (numbered sh d l "serac/release-pad" 0))
      ((pairs sh S).sign l)) x).run' 0) x = (pairs sh S).others.foldlM (fun x l => (List.mapM (padFour
      (τ' l (numbered sh d l "serac/release-pad" 0)) ((pairs sh S).sign l)) x).run' 0) x :=
    foldlM_congr (fun l m x => by rw [h l m]) x
  have b (z) : (pairs sh S).others.foldlM (fun z l => (padQ (τ l (numbered sh d l "serac/response" 0)) ((pairs sh S).sign l) z).run' 0) z =
      (pairs sh S).others.foldlM (fun z l => (padQ (τ' l (numbered sh d l "serac/response" 0)) ((pairs sh S).sign l) z).run' 0) z :=
    foldlM_congr (fun l m x => by rw [h' l m]) z
  simp only [release, a, b]
theorem among_congr {a b} (h : Same sh S τ τ' (plain sh d · a)) (h' : Same sh S τ τ' (plain sh d · b)) (x) :
    OnStreams.among sh τ S d a b x = OnStreams.among sh τ' S d a b x :=
  foldlM_congr (fun l m x => by rw [h l m, h' l m]) _
theorem answer_congr {reply} (h : ∀ label ∈ ["serac/answer-p", "serac/answer-k", "serac/answer-mask"],
    Same sh S τ τ' (plain sh (second d reply) · label)) (hand κ kit e z) :
    answer sh τ hand S d κ kit reply e z = answer sh τ' hand S d κ kit reply e z := by
  have mask (y) : (pairs sh S).others.foldlM (fun y l => (padQ (τ l (plain sh (second d reply) l "serac/answer-mask"))
      ((pairs sh S).sign l) y).run' 0) y = (pairs sh S).others.foldlM (fun y l =>
      (padQ (τ' l (plain sh (second d reply) l "serac/answer-mask")) ((pairs sh S).sign l) y).run' 0) y :=
    foldlM_congr (fun l m x => by rw [h _ (by simp) l m]) y
  simp only [answer, among_congr (h "serac/answer-p" (by simp)) (h "serac/answer-k" (by simp)), mask]

theorem seal_congr {n} (h : SealsAt sh.group.profile n → Same sh S τ τ' (tagInput sh d n · sh.me.val) ∧ Same sh S τ τ' (tagInput sh d n sh.me.val))
    (b) : «seal» sh τ S d n b = «seal» sh τ' S d n b := by
  unfold «seal»
  dsimp only
  split
  · obtain ⟨h, h'⟩ := h ‹_›
    rw [List.flatMap_congr fun l m => by rw [h l m], List.flatMap_congr (f := fun l => Mldsa.read (τ l (tagInput sh d n sh.me.val l)) 0 32)
      fun l m => by rw [h' l m]]
  · rfl

theorem reads_holds : Reads := by
  intro sh τ τ' hand secrets m a x y g
  have same {u : ℕ → Query} (h : ∀ l, u l ∈ padsUsed sh a.signers x.d x.sent (stageOf y) x.opened l) : Same sh a.signers τ τ' u :=
    fun l c => g l c _ (List.mem_append_right _ (h l))
  have e0 := seal_congr (sh := sh) (S := a.signers) (d := x.d) (τ := τ) (τ' := τ') (n := x.sent) fun s =>
    ⟨fun l c => g l c _ (by simp [uses, s]), fun l c => g l c _ (by simp [uses, s])⟩
  unfold step
  dsimp only
  split
  · rename_i n0
    rw [top_congr (same fun l => by simp [padsUsed, n0]), ← n0, e0]
  rename_i n0
  split
  · rename_i n1
    split
    swap
    · rfl
    rename_i y
    have e1 := stage_congr (d := x.d) (s := y.stage.val) (same fun l => by simp [padsUsed, n0, n1, stageOf])
    by_cases last : x.sent = stages sh.group.profile
    · have e2 := mask_congr (d := x.d) (same fun l => by simp [padsUsed, last, last ▸ n0])
      by_cases first : sh.group.profile.kind = .First
      · have e3 := tags_congr (d := x.d) fun v hv => same (u := (numbered sh x.d · "serac/tag" v)) fun l => by
          simp only [padsUsed, last, last ▸ n0, first, if_true, if_false, le_refl, lt_irrefl]
          exact .tail _ (.tail _ (List.mem_map.2 ⟨v, hv, rfl⟩))
        simp only [e0, e1, e2, e3]
      · simp only [e0, e1, e2, first, and_false, if_false]
    · simp only [e0, e1, last, false_and, if_false]
  rename_i n2
  refine congrArg _ (funext fun κ => ?_)
  split
  · rename_i c
    exact release_congr (same fun l => by simp [padsUsed, n0, n2, c]) (same fun l => by simp [padsUsed, n0, n2, c]) ..
  rename_i c
  split
  · rename_i n3
    have := among_congr (d := x.d) (a := "serac/open-p") (b := "serac/open-k") (same fun l => by simp [padsUsed, n3, c]) (same fun l => by simp [padsUsed, n3, c])
    split
    · simp only [opens, this]
    · rfl
  · rename_i n3
    have := answer_congr (d := x.d) (reply := x.opened) fun label hl => same (u := (plain sh (second x.d x.opened) · label)) fun l => by
      simp only [padsUsed, n0, n2, n3, c, if_false]
      exact List.mem_map.2 ⟨label, hl, rfl⟩
    simp only [this]

end Refine.Serac.Proof.Trails
