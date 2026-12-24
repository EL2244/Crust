import KeyMoves.Bytes.Proof.Parse

/-! # A reading depends on the strings that it looks up -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {G : Scene F} {b b₀ : Book F} {l l' : List ℕ}
namespace Book
variable (G b b₀ l) in
def Same : Prop := ∀ s ∈ l, b.find G s = b₀.find G s
namespace Same
theorem mono (h : Same G b b₀ l) (sub : l' ⊆ l) : Same G b b₀ l' := fun s m => h s (sub m)
theorem one (h : Same G b b₀ l) {s} (m : s ∈ l) : Same G b b₀ [s] := h.mono (by simpa)
theorem name {d} (h : Same G b b₀ [d]) : b.name G d = b₀.name G d := by simp only [Book.name, h d (by simp)]
theorem key {d} (h : Same G b b₀ [d]) : b.key G d = b₀.key G d := by simp only [Book.key, h d (by simp)]
theorem nonce {x : Nonce} (h : Same G b b₀ [x.2]) : b.nonce G x = b₀.nonce G x := by simp only [Book.nonce, h x.2 (by simp)]
theorem via {k g} (h : Same G b b₀ [bits k]) : b.via G k g = b₀.via G k g := by
  cases k <;> simp only [Book.via]
  rw [h _ (by simp [bits])]
theorem ct {x : Ct (On T)} (h : Same G b b₀ [bits x.secret]) : b.ct G x = b₀.ct G x := by simp only [Book.ct, h.via]
theorem half {t nc i j k} (h : Same G b b₀ [bits k]) : b.half G t nc i j k = b₀.half G t nc i j k := h.via
theorem seedHash {i k} (h : Same G b b₀ [bits k]) : b.seedHash G i k = b₀.seedHash G i k := h.via
theorem mark {r W k} (h : Same G b b₀ [bits k]) : b.mark G r W k = b₀.mark G r W k := h.via
theorem print {r j i k} (h : Same G b b₀ [bits k]) : b.print G r j i k = b₀.print G r j i k := h.via
theorem «seal» {x : Seal (On T)} (h : Same G b b₀ [x.string]) : b.seal G x = b₀.seal G x := by
  rcases x with k | _
  · cases k <;> simp only [Book.seal]
    rw [h _ (by simp [Seal.string, bits])]
  · rfl
theorem wrap {x : Wrap (On T)} (h : Same G b b₀ (x.keys.map bits)) : b.wrap G x = b₀.wrap G x := by
  have : b.Covers G x = b₀.Covers G x := funext fun w => propext <| and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₃_congr fun i k k' => imp_congr_right fun e => imp_congr_right fun _ => exists_congr fun c => and_congr_right fun a => by
      rw [h c (List.mem_map.2 ⟨k, List.mem_of_getElem? e, by rw [a]; rfl⟩)]
  simp only [Book.wrap, this]
theorem wrapTo {p} {x : Wrap (On T)} (h : Same G b b₀ (x.keys.map bits)) : b.wrapTo G p x = b₀.wrapTo G p x := by simp only [Book.wrapTo, h.wrap]
theorem invite {x : Invite (On T)} (h : Same G b b₀ x.strings) : b.invite G x = b₀.invite G x := by
  cases x
  · rfl
  · simp only [Book.invite, name h]
theorem leaf {K nc} {x : Leaf (On T)} (h : Same G b b₀ x.strings) : b.leaf G K nc x = b₀.leaf G K nc x := by
  simp only [Book.leaf, (h.one (by simp [Leaf.strings])).ct (x := x.ct), (h.one (by simp [Leaf.strings])).half (k := x.half),
    (h.one (by simp [Leaf.strings])).half (k := x.tagKey)]
theorem heard {x} (h : Same G b b₀ (x.map (·.2.2))) : b.heard G x = b₀.heard G x :=
  List.map_congr_left fun y m => by rw [(h.one (List.mem_map_of_mem m)).nonce]
theorem pairs {x} (h : Same G b b₀ (x.map (·.2))) : b.pairs G x = b₀.pairs G x :=
  List.map_congr_left fun y m => by rw [(h.one (List.mem_map_of_mem m)).name]
theorem sealRow {x} (h : Same G b b₀ (x.map (·.2.string))) : b.sealRow G x = b₀.sealRow G x :=
  List.map_congr_left fun y m => by rw [(h.one (List.mem_map_of_mem m)).seal]
theorem seals {x} (h : Same G b b₀ (sealStrings x)) : b.seals G x = b₀.seals G x :=
  List.map_congr_left fun y m => by rw [(h.mono fun s e => List.mem_flatMap.2 ⟨y, m, e⟩).sealRow]
theorem names (h : Same G b b₀ l) : l.map (b.name G) = l.map (b₀.name G) := List.map_congr_left fun _ m => (h.one m).name
theorem sheet {x : Sheet (On T)} (h : Same G b b₀ x.strings) : b.sheet G x = b₀.sheet G x := by
  simp only [Book.sheet, (h.one List.mem_cons_self).name, (h.mono (List.subset_cons_self ..)).seals]
theorem genesis {x : Genesis (On T)} (h : Same G b b₀ [x.kid]) : b.genesis G x = b₀.genesis G x := by simp only [Book.genesis, h.name]
theorem request {x : Request (On T)} (h : Same G b b₀ x.strings) : b.request G x = b₀.request G x := by
  simp only [Book.request, (h.one List.mem_cons_self).nonce, (h.one (by simp [Request.strings])).ct (x := x.ct),
    (h.mono (l' := x.names) fun s m => by simp [Request.strings, m]).names]
theorem order {x : Order (On T)} (h : Same G b b₀ x.strings) : b.order G x = b₀.order G x := by
  have : x.salts.map (b.nonce G) = x.salts.map (b₀.nonce G) :=
    List.map_congr_left fun y m => (h.one (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))))).nonce
  simp only [Book.order, this, (h.one (by simp [Order.strings])).name (d := x.gen), (h.one (by simp [Order.strings])).name (d := x.source),
    (h.one (by simp [Order.strings])).name (d := x.su)]
theorem entry {p} {x : Entry (On T)} (h : Same G b b₀ x.strings) : b.entry G p x = b₀.entry G p x := by
  cases x <;> simp only [Book.entry]
  exacts [congrArg _ (wrapTo h), congrArg _ (sealRow h)]
theorem answer {p} {x : KeyMoves.Answer (On T)} (h : Same G b b₀ x.strings) : b.answer G p x = b₀.answer G p x := by
  simp only [Book.answer, Answer.mk.injEq]
  refine ⟨List.map_congr_left fun y m => ?_, ?_, List.map_congr_left fun y m => ?_⟩
  · rw [(h.one (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m)))).name]
  · rcases e : x.ct with _ | c
    · rfl
    · exact congrArg some (h.one (by simp [Answer.strings, e])).ct
  · have := h.mono (l' := y.1 :: y.2.2.keys.map bits) fun s e => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, e⟩)
    rw [(this.one List.mem_cons_self).name, (this.mono (List.subset_cons_self ..)).wrapTo]
theorem use {x : Use (On T)} (h : Same G b b₀ x.strings) : b.use G x = b₀.use G x := by cases x <;> simp only [Book.use] <;> rw [name h]
theorem pairUse {x : PairUse (On T)} (h : Same G b b₀ x.strings) : b.pairUse G x = b₀.pairUse G x := by cases x <;> simp only [Book.pairUse] <;> rw [name h]
theorem birth {x : Birth (On T)} (h : Same G b b₀ (x.heard :: x.list.map (·.2))) : b.birth G x = b₀.birth G x := by
  simp only [Book.birth, (h.one List.mem_cons_self).name, (h.mono (List.subset_cons_self ..)).pairs]
theorem cons {s} : Same G b b₀ (s :: l) ↔ Same G b b₀ [s] ∧ Same G b b₀ l := by simp [Same]
theorem append : Same G b b₀ (l ++ l') ↔ Same G b b₀ l ∧ Same G b b₀ l' := by simp [Same, or_imp, forall_and]
theorem word {x : Word (On T)} (h : Same G b b₀ x.strings) : b.word G x = b₀.word G x := by
  cases x <;> simp only [Book.word]
  case half | tagKey => have a := cons.1 h; have c := cons.1 a.2; rw [a.1.nonce, c.1.ct, c.2.invite]
  case leaf | dispute => have a := cons.1 h; have c := append.1 a.2; rw [a.1.nonce, c.1.invite, c.2.leaf]
  case heard => have c := append.1 h; rw [c.1.invite, c.2.heard]
  case pair => have a := cons.1 h; rw [a.1.name, a.2.ct]
  case tag => have a := cons.1 h; have c := cons.1 a.2; rw [a.1.name, c.1.ct, c.2.entry]
  case entry =>
    have a := cons.1 h; have c := cons.1 a.2
    rw [a.1.name, c.1.print, List.map_congr_left fun y m => by rw [(c.2.one (List.mem_map_of_mem m)).mark]]
  case su => have a := cons.1 h; rw [a.1.name, a.2.pairs]
  case seeds => have a := cons.1 h; rw [a.1.name, List.map_congr_left fun y m => by rw [(a.2.one (List.mem_map_of_mem m)).seedHash]]
  case seals => have a := cons.1 h; rw [a.1.name, a.2.seals]
  case sheet => rw [sheet h]
  case cellPad | saltPad => have a := cons.1 h; have c := cons.1 a.2; rw [a.1.name, c.1.ct, c.2.request]
  case answer => have c := append.1 h; rw [c.1.request, c.2.answer]
  case genesis => rw [genesis h]
  case bare => have a := cons.1 h; have c := cons.1 a.2; have e := cons.1 c.2; rw [a.1.name, c.1.name, e.1.name, e.2.name]
  case order => rw [order h]
  case seed => have a := cons.1 h; rw [a.1.name, a.2.use]
  case link => have a := cons.1 h; rw [a.1.name, a.2.pairUse]
  all_goals rw [name h]
end Same
end Book

end KeyMoves.Bytes
