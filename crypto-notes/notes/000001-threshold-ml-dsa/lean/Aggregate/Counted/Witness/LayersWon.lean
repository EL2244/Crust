import Aggregate.Counted.Witness.TwoLayer
import Aggregate.Outer.Witness.Accepts
/-! # The games of two layers and of the tree can be won on the wire -/
noncomputable section
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Aggregate.Planted.Layers.Witness
open Classical Common Cost Form Forgers Forgers.Witness Fips204
open Aggregate.Iop (Word)
open Aggregate.Iop.CompileOuter (Words)
open Cost.Data (code)

/-- A player that registers one list and then writes its output. -/
def hopes (X : Setting) (l : X.F.List') (y : X.F.Salt → X.Y) : Planted.Player X 1 := fun _ =>
  .ask (.inl (.inl (.inr (.inr l)))) fun s => .ret (y s)
/-- It makes one registration and no other move, and wins with a chance above 0. -/
def Won (X : Setting) : Prop := ∃ l y t o, Capped (hopes X l y) ⟨0, 0, 0, 0, t, o, 1, 0⟩ ∧ 0 < advantage (reader (hopes X l y)).whole.machine
/-- One list and one output serve each player that makes this move and gives this output on keys of at most 2^20 bits. -/
def Hoped (X : Setting) : Prop := ∃ l y, ∀ B : Planted.Player X 1,
  (∀ i, (∀ u, (code (i.1 u)).size ≤ 2 ^ 20) → B i = hopes X l (fun _ => y) i) → 0 < advantage (reader B).whole.machine
/-- At zero matrices, with the model's extractor and the bounds of the priced claims, such a player exists. It hopes for one honest
key and for values of the hash. -/
def CanBeWon : Prop := (∃ i : Layered, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (twoLayer i)) ∧
  ∃ i : Grown, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (treeSetting i)

theorem wins {X : Setting} {k : X.Γ.PK × X.Γ.SK} (hk : Can X.Γ.keygen k) (l : X.F.List') (hl : ¬ X.F.hashed l) (y : X.F.Salt → X.Y)
    (T : X.D.Table) (s : X.F.Salt) (D) (m : Bytes)
    (plain : NoDraw (X.F.proof.verify (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2))
    (ends : Outer.Ends D (X.F.proof.verify (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2) True)
    (taken : X.F.admitted T [(l, s)] (X.said (y s)).1) (listed : (k.1, m) ∈ X.F.asserts (X.said (y s)).1)
    (B : Planted.Player X 1) (hB : B (fun _ => k.1, s) = hopes X l y (fun _ => k.1, s)) :
    0 < advantage (reader B).whole.machine := by
  refine Can.pos ?_
  obtain ⟨log, hlog⟩ := can_oracle (R := Call.Answer (F := X.F) (U := 1)) X.F.proof D plain ends (fun _ => none) nofun
  have all : Can (each 1 fun _ => X.Γ.keygen) fun _ => k := by
    refine Can.bind ?_ hk
    exact funext fun i => Fin.cases rfl (·.elim0) i
  refine Can.bind ?_ all
  refine ⟨T, PMF.mem_support_uniformOfFintype _, s, PMF.mem_support_uniformOfFintype _, ?_⟩
  change Can (Prog.bind (Prog.bind (Prog.serve _ (Prog.bind (Prog.serve _ (Prog.via _ (_ <$> Prog.via _ (B (fun _ => k.1, s)))) _) _) _) _) _) _
  rw [hB]
  change Can (Prog.bind (Prog.bind (Prog.bind (Form.host _ _ _ (.register l) ⟨[], [], []⟩) _) _) _) _
  rw [Law.bind_assoc, Law.bind_assoc]
  refine Can.bind (a := (s, ⟨[], [], [(l, s)]⟩)) ?_ (by
    simp only [Form.host, if_neg hl]; exact ⟨s, PMF.mem_support_uniformOfFintype _, rfl⟩)
  have run : Can (Prog.bind ((X.F.proof.verify (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2).serve
      (R' := Call.Answer (F := X.F) (U := 1)) X.F.proof.oracle fun _ => none) fun r => .ret ((X.said (y s)).1, r.1,
        X.F.proof.extract r.2 (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2))
      ((X.said (y s)).1, True, X.F.proof.extract log (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2) := by
    refine Can.bind ?_ hlog
    rfl
  refine Can.bind ?_ (run.serve _ _)
  exact eq_true ⟨0, (k.1, m), ⟨trivial, taken⟩, listed, rfl, nofun, nofun⟩
theorem won {X : Setting} {k : X.Γ.PK × X.Γ.SK} (hk : Can X.Γ.keygen k) (l : X.F.List') (hl : ¬ X.F.hashed l) (y : X.F.Salt → X.Y) (o : ℕ)
    (ho : ∀ s, (code (y s)).size ≤ o) (T : X.D.Table) (s : X.F.Salt) (D) (m : Bytes)
    (plain : NoDraw (X.F.proof.verify (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2))
    (ends : Outer.Ends D (X.F.proof.verify (X.F.stmt T s (X.said (y s)).1) (X.said (y s)).2) True)
    (taken : X.F.admitted T [(l, s)] (X.said (y s)).1) (listed : (k.1, m) ∈ X.F.asserts (X.said (y s)).1) (small : (code k.1).size ≤ 2 ^ 20) : Won X ∧ Hoped X :=
  ⟨⟨l, y, (code (.inl (.inl (.inr (.inr l))) : Planted.Move X 1)).size, o, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.one_mul _).le, fun _ => trivial⟩, ho, fun _ => ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
    ⟨(Nat.zero_mul _).le, fun _ => trivial⟩⟩, wins hk l hl y T s D m plain ends taken listed _ rfl⟩,
    l, y s, fun B h => wins hk l hl (fun _ => y s) T s D m plain ends taken listed B (h _ fun _ => small)⟩
theorem honest : ∃ pk sk : Bytes, Can (mldsa65 real priced).keygen (pk, sk) ∧ Expands 1024 1 [(pk, 1)] := by
  obtain ⟨pk, sk, hk, -⟩ := Fips204.Witness.keyGens.2.1
  replace hk : keyGenInternal ml65 real priced (List.ofFn fun i : Fin 32 => Fips204.Witness.key65.seed.getD i 0) = some (pk, sk) := by
    rw [show List.ofFn (fun i : Fin 32 => Fips204.Witness.key65.seed.getD i 0) = Fips204.Witness.key65.seed by decide]
    exact keyGenInternal_keeps _ Bound.least priced ⟨le_rfl, le_rfl, by decide, by decide⟩ _ hk
  exact ⟨pk, sk, ⟨_, PMF.mem_support_uniformOfFintype _, congrArg (Option.getD · (([], []) : Bytes × Bytes)) hk⟩,
    honestExpands priced _ _ 1 1 le_rfl hk (by decide) le_rfl⟩
theorem parts {pk : Bytes} {n : ℕ} (h : Expands 1024 n [(pk, 1)]) :
    pk.length = 1952 ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome :=
  ⟨(h.2.1 (pk, 1) List.mem_cons_self).1, _, h.2.2 (pk, 1) List.mem_cons_self⟩
theorem key_short {pk : Bytes} {n : ℕ} (h : Expands 1024 n [(pk, 1)]) : (code pk).size ≤ 2 ^ 20 := by
  rw [size_bytes, (parts h).1]; decide
theorem all_kept (n P : ℕ) (h : 0 < P) : ((List.ofFn fun i : Fin n => ((0 : Fin n → Fin (2 ^ 48)) i).val % 2 ^ 46).filter (· < P)).length = n := by
  rw [List.filter_eq_self.2 fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact decide_eq_true h, List.length_ofFn]
theorem zero_read (m : ℕ) : ((Streams.pairs m).read (0 : Digest.Family.Draws 8600)).isSome := by
  have : (Digest.Family.valuesOf 8192 (0 : Digest.Family.Draws 8600)).isSome := by
    unfold Digest.Family.valuesOf Digest.Family.keptIn
    rw [if_neg (by rw [all_kept _ _ (by decide)]; decide)]; rfl
  simp only [Streams.pairs, Option.isSome_map]; exact this
theorem size_salted {α β : Type} [Data α] [Data β] (a : α) (b : β) (s : Fin 56 → Fin 256) :
    (code (a, s, b)).size ≤ (code a).size + (code b).size + 452 := by
  have := size_string s; simp only [size_pair]; omega

theorem layer_won : ∃ i : Layered, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (twoLayer i) := by
  obtain ⟨pk, sk, hk, he⟩ := honest
  replace he : Expands 1024 16128 [(pk, 1)] := ⟨by simp, he.2⟩
  let i : Layered := ⟨Reader.Mod.Wit.F0, (Outer.core (Iop.Mod.Scheme.closedForm Reader.Mod.Wit.F0 Outer.koetter)).extract, priced, 1024⟩
  refine ⟨i, ⟨fun _ _ _ _ _ => rfl, fun R D x _ => layer_ends _ R D x⟩, rfl, rfl, ?_⟩
  have said (s) : (twoLayer i).said ([(pk, 1)], s, Reader.Mod.Wit.com0, .inr [], Reader.Mod.Wit.object0) =
      ((⟨[(pk, 1)], s, Reader.Mod.Wit.com0, .one [], Reader.Mod.Wit.object0⟩ : Built.Sub), ()) := by
    dsimp only [twoLayer]; rw [if_pos he, if_pos he]; rfl
  refine And.left (b := Hoped (twoLayer i)) <| won (X := twoLayer i) hk (.inl [(pk, 1)]) nofun (fun s => ([(pk, 1)], s, Reader.Mod.Wit.com0, .inr [], Reader.Mod.Wit.object0)) _
    (fun s => size_salted _ _ s) (fun _ => (0 : Digest.Stream)) (0 : Iop.KeyLists.Salt) (fun _ => some Reader.Wit.u0) [] ?_ ?_ ?_ ?_
    (key_short he) <;> rw [said]
  · exact fun _ _ => noDraw_via _ (noDraw_map _ (noDraw_prog _))
  · refine (congrArg (fun x => Outer.Ends _ ((twoLayer i).F.proof.verify x ()) True) (if_pos trivial)).mpr ⟨Reader.Wit.u0, rfl, Reader.Wit.u0, rfl, ?_⟩
    rw [← eq_true (Option.isSome_iff_ne_none.1 (Reader.Mod.Wit.accepts (F := i.fixed) (M := []) (fun _ _ _ _ _ => rfl) (Nat.zero_le _)))]
    exact Outer.ends_const _ (· ≠ none) _ _
  · refine ⟨.inl List.mem_cons_self, ?_, fun k h => ?_⟩
    · simp [Iop.Mod.Scheme.Refuses, Iop.KeyLists.Refuses, (parts he).1]
    · obtain rfl : k = pk := List.mem_singleton.1 h
      refine ⟨?_, (parts he).2⟩
      unfold Digest.matrixOf Digest.kept
      rw [if_neg (by rw [all_kept _ _ (by decide)]; decide)]; rfl
  · refine List.mem_map.2 ⟨(0, []), List.mem_map.2 ⟨0, (Finset.mem_sort _).2 (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 Nat.one_pos, ?_⟩), rfl⟩, rfl⟩
    have hn : Iop.KeyLists.listSize Reader.Mod.Wit.com0 = 1 := by decide +kernel
    have e : Built.Sub.entry ⟨[(pk, 1)], 0, Reader.Mod.Wit.com0, .one [], Reader.Mod.Wit.object0⟩ 0 = Reader.entryOf [0, 1] := by
      unfold Built.Sub.entry; dsimp only; rw [hn]; rfl
    unfold Built.Sub.indices
    rw [e]
    exact Finset.mem_image.2 ⟨0, by decide, rfl⟩
theorem tree_won : ∃ G f, ∀ e, Won (treeSetting ⟨G, 1, f, e, priced, 1024⟩) ∧ Hoped (treeSetting ⟨G, 1, f, e, priced, 1024⟩) := by
  obtain ⟨pk, sk, hk, he⟩ := honest
  replace he : Expands 1024 16384 [(pk, 1)] := ⟨by simp, he.2⟩
  obtain ⟨n, hN⟩ : ∃ n, n = Tree.block157 + Tree.words157 := ⟨_, rfl⟩
  let c : Iop.Fidelity.Tie.Cert := ⟨#[], #[], #[], #[], #[], #[]⟩
  let f : Tree.Files := ⟨fun _ => [], fun _ _ => c, fun _ => [], fun _ => c⟩
  let G : Tree.Fixed := ⟨fun _ _ _ => 0, 0, fun _ => [], 0, 0, Tree.onRequest⟩
  refine ⟨G, f, fun e => ?_⟩
  let i : Grown := ⟨G, 1, f, e, priced, 1024⟩
  let com : Words Reader.Nw := ⟨[Fin.ofNat _ (0x6f + 2 ^ 8 + 2 ^ 32)], by decide⟩
  let by' : Bytes := 157 :: 1 :: 1 :: List.replicate (8 * (184 + n)) 0
  have hn : Iop.KeyLists.listSize com = 1 := by decide +kernel
  have hsig (z) : Tree.Claim.signers ⟨z, com, [], by'⟩ = {0} := by
    rw [Tree.Claim.signers, hn]
    exact (Finset.filter_congr (q := fun j => (1 : ℕ).testBit j) fun j hj => by
      rw [show 2 + j / 8 = 2 by have := Finset.mem_range.1 hj; omega, Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]; rfl).trans (by decide)
  have acc (z) : Outer.Ends (fun _ => some Reader.Wit.u0) ((Tree.system (Tree.fixed G f) 1).verify ⟨z, com, [], by'⟩ ()) True := by
    have hw : Tree.Claim.words ⟨z, com, [], by'⟩ = List.replicate (184 + n) 0 := by
      rw [Tree.Claim.words, hn]; exact Reader.Wit.wordsOf_zeros _
    have hst : Tree.Claim.statement (Tree.fixed G f) ⟨z, com, [], by'⟩ = Tree.st157 := by
      rw [Tree.Claim.statement, hn, hw, List.take_replicate, min_eq_left (Nat.le_add_right _ _), hsig]
      show [1, 65535] ++ List.ofFn (0 : Fin 7 → Word) ++ (List.range 7).map (fun i => com.at (1 + i)) ++ Iop.KeyLists.saltOf com ++
        List.replicate 9 0 ++ List.replicate 184 0 ++ Iop.KeyLists.bitWords {0} 4 ++ (Iop.MessageClaim.selWords []).map BitVec.toFin ++
        List.ofFn (0 : Fin 7 → Word) ++ [Iop.KeyLists.wd 66] = _
      decide +kernel
    refine Tree.accepts_of rfl ((congrArg List.length hst).trans (by decide +kernel))
      (by rw [hw, List.drop_replicate, Nat.add_sub_cancel_left, hN]) ⟨hn.ge, by rw [hn]; norm_num, ⟨_, rfl, by rw [hn]; rfl⟩,
      by rw [hsig]; simp, by rw [hsig, hn]; simp, Nat.zero_le _, le_rfl, by rw [hw, List.length_replicate]; omega, ?_⟩
    show (0 : Iop.Fields.E4) = Iop.Fidelity.Fold.el _ _ _
    have z : ∀ l ∈ List.range 4, Tree.st157.getD (32 + 4 * 45 + l) 0 = 0 := by decide +kernel
    rw [hst, List.map_congr_left (g := fun _ => 0) fun l hl => by simp only [z l hl]; simp [Iop.Fields.word]]
    simp [Iop.Fidelity.Fold.el, Iop.Fidelity.Transcript.elem, List.range_succ, Finset.sum_range_succ, ← Iop.Fidelity.embAlg_apply]
  have said (s) : (treeSetting i).said ([(pk, 1)], s, com, [], by') = ((⟨[(pk, 1)], s, com, [], by'⟩ : Tree.Sub), ()) := by
    dsimp only [treeSetting]; rw [if_pos he, if_pos he]; rfl
  refine won (X := treeSetting i) hk (.inl [(pk, 1)]) nofun (fun s => ([(pk, 1)], s, com, [], by')) _
    (fun s => size_salted _ _ s) (fun _ => (0 : Digest.Family.Draws 8600)) (0 : Iop.KeyLists.Salt) (fun _ => some Reader.Wit.u0) [] ?_ ?_ ?_ ?_
    (key_short he) <;> rw [said]
  · exact fun _ _ => noDraw_via _ fun _ => by
      dsimp only; split_ifs; exacts [noDraw_map _ (noDraw_prog _), trivial]
  · exact (congrArg (fun x => Outer.Ends _ ((treeSetting i).F.proof.verify x ()) True) (if_pos trivial)).mpr (acc _)
  · refine ⟨.inl List.mem_cons_self, by simp, by simp [Tree.keys], fun k h => ?_⟩
    obtain rfl : k = pk := List.mem_singleton.1 h
    exact ⟨(parts he).1, zero_read 6048, (parts he).2⟩
  · refine List.mem_map.2 ⟨0, (Finset.mem_sort _).2 ?_, rfl⟩
    change 0 ∈ Tree.Claim.signers ⟨com, com, [], by'⟩
    rw [hsig]; exact Finset.mem_singleton_self 0
theorem canBeWon : CanBeWon := ⟨layer_won, let ⟨G, f, h⟩ := tree_won
  ⟨⟨G, 1, f, (Grown.check ⟨G, 1, f, fun _ _ _ _ => 0, priced, 1024⟩).extract, priced, 1024⟩, (tree_model _ rfl).1, rfl, rfl, (h _).1⟩⟩
end Aggregate.Planted.Layers.Witness
