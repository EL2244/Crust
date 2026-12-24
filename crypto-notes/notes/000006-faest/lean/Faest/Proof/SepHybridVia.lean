import Faest.Proof.SepHybridDefs
/-! The handler of the hybrids as a program that calls the cipher. -/
namespace Faest.Sep.Hybrid
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge Ideal.Calls

section
variable {S : Sig} {κ n m : Nat} {α β : Type}

def Imp (n : Nat) (p : Cipher κ 128 → Prog S α) : Prop :=
  ∃ B : Prog (S.cipher κ 128) α, B.Calls n ∧ ∀ E, B.given E = p E

theorem Imp.const (p : Prog S α) : Imp 0 fun _ : Cipher κ 128 => p := ⟨up p, calls_up p, given_up p⟩

theorem Imp.mono {p : Cipher κ 128 → Prog S α} (h : Imp n p) (hn : n ≤ m) : Imp m p :=
  let ⟨B, h1, h2⟩ := h; ⟨B, AtMost.mono h1 hn, h2⟩

theorem Imp.congr {p p' : Cipher κ 128 → Prog S α} (h : Imp n p) (e : ∀ E, p' E = p E) : Imp n p' := funext e ▸ h

theorem Imp.bind {p : Cipher κ 128 → Prog S α} {f : α → Cipher κ 128 → Prog S β} (h : Imp n p) (hf : ∀ a, Imp m (f a)) :
    Imp (n + m) fun E => (p E).bind fun a => f a E := by
  obtain ⟨B, h1, h2⟩ := h
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice hf
  exact ⟨B.bind G, AtMost.bind h1 fun a => (hG a).1, fun E => by
    rw [given_bind, h2]; exact congrArg _ (funext fun a => (hG a).2 E)⟩

theorem Imp.after (p : Prog S α) {f : α → Cipher κ 128 → Prog S β} (hf : ∀ a, Imp m (f a)) :
    Imp m fun E => p.bind fun a => f a E := ((Imp.const p).bind hf).mono (by omega)

theorem Imp.mapList {f : α → Cipher κ 128 → Prog S β} {l : List α} (h : ∀ a ∈ l, Imp m (f a)) :
    Imp (l.length * m) fun E => mapList (f · E) l := by
  induction l with
  | nil => exact (Imp.const (.pure [])).mono (Nat.zero_le _)
  | cons a l ih =>
    exact ((h a (.head _)).bind fun b => (ih fun x hx => h x (.tail _ hx)).bind fun bs =>
      Imp.const (.pure (b :: bs))).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)

abbrev Val (S : Sig) (n : Nat) (f : Cipher κ 128 → α) : Prop := Imp (S := S) n fun E => .pure (f E)

theorem Val.bind {f : Cipher κ 128 → α} {g : α → Cipher κ 128 → β} (h : Val S n f) (hg : ∀ a, Val S m (g a)) :
    Val S (n + m) fun E => g (f E) E := Imp.bind h hg

theorem Val.list {f : α → Cipher κ 128 → β} {l : List α} (h : ∀ a ∈ l, Val S m (f a)) :
    Val S (l.length * m) fun E => l.map (f · E) :=
  (Imp.mapList h).congr fun _ => (pr_mapList_pure _ _).symm

theorem Val.blk (iv) {p : Prog (Blk κ) α} (h : p.AtMost (fun _ => true) n) {f : Cipher κ 128 → α}
    (e : ∀ E, ev (S := S) E.enc iv p = .pure (f E)) : Val S n f :=
  ⟨enc iv p, calls_enc h, fun E => (given_enc iv p E).trans (e E)⟩

theorem Val.enc (k : BitVec κ) (x : Block) : Val S 1 fun E => E.enc k x :=
  ⟨cipAsk ⟨true, k, x⟩, atMost_ask (S := S.cipher κ 128) _, fun _ => rfl⟩
end

variable {C : Ctx} {S : Sig}

theorem val_prg (k : C.Key) (iv t m) : Val S (nblk m) fun E : C.Ciph => (C.withE E).prg k iv t m :=
  Val.blk iv ((tr_prgB k t m).mono fun _ _ h => by rw [h, keyed_length]; exact Nat.le_refl _).atMost fun E => ev_prgB ..

theorem val_leaf (uh : BitVec (3 * C.P.lam)) (iv i) (r : C.Key) : Val (α := C.Key × C.Com) S (nblk (leafBits C)) fun E : C.Ciph => (C.withE E).leafCommit uh iv i r :=
  Val.blk iv ((tr_leafB C uh i r).mono fun _ _ h => by rw [h.2, keyed_length]; exact Nat.le_refl _).atMost
    fun E => ev_leafB C E iv ..

theorem val_expand (iv M) (k : Array C.Key) : Val (α := Array C.Key) S ((C.P.L - 1) * nblk (2 * C.P.lam)) fun E : C.Ciph => (C.withE E).expandTree iv M k :=
  Val.blk iv ((tr_expandB C M _ k).mono fun _ u h => by
    have := congrArg List.length h
    rw [List.length_map, Tree.Sz.length_flatMap_const _ fun _ => prgSet_length _ _] at this
    rw [this]
    exact Nat.mul_le_mul_right _ (by simpa using List.length_filter_le (!M ·) (List.range (C.P.L - 1)))).atMost
    fun E => Sane.ev_expandB C E iv M k

theorem val_hybOut (hP : ParamsOK C.P) (h) (δ : C.Chal) (ivpre iv) (uh : BitVec (3 * C.P.lam)) (f : Fresh C) :
    Val S C.W fun E => Tree.down E ((C.withE E).hybOut h δ ivpre iv uh (Tree.up E f)) := by
  let leaf (keys : Array C.Key) (i : Nat) (E : C.Ciph) : C.Key × C.Com :=
    if h ≤ C.D then (C.withE E).leafCommit uh iv i (keys.getD (C.P.pos i (C.idx δ i)) 0) else (f.sds.getD i 0, f.coms.getD i 0)
  have hl (keys i) : Val (α := C.Com × C.Stream) S (nblk (leafBits C) + nblk C.P.lhat) fun E =>
      ((leaf keys i E).2, (C.withE E).stream iv i (leaf keys i E).1) := by
    refine Val.bind (β := C.Com × C.Stream) (f := leaf keys i) (g := fun a E => (a.2, (C.withE E).stream iv i a.1)) ?_ fun a => ?_
    rotate_left
    · have := val_prg (C := C) (S := S) a.1 iv (i + 2 ^ 31) C.P.lhat
      exact Val.bind this (g := fun (s : C.Stream) _ => (a.2, s)) fun _ => Imp.const _
    unfold leaf; split
    · exact val_leaf ..
    · exact (Imp.const _).mono (Nat.zero_le _)
  have := Val.bind (val_expand (S := S) (C := C) iv (fun α => depth α < h) f.keys.toArray) fun keys =>
    Val.bind (Val.list (l := List.range C.P.tau) fun i _ => hl keys i) fun lv =>
      Val.bind (val_prg (C := C) (keys.getD 0 0) iv (2 ^ 31 - 1) (10 * C.P.w)) (g := fun u _ => (⟨ivpre,
        (C.revealed δ).map fun α => keys.getD α 0, if h = 0 then u else f.uhi, Vector.ofFn fun i => (lv.getD i (0, 0)).1,
        Vector.ofFn fun i => if h < C.nh then (lv.getD i (0, 0)).2 else f.hid[i]⟩ : TreeOut C)) fun _ => Imp.const _
  refine (this.mono ?_).congr fun E => congrArg _ ?_
  · have := Nat.mul_le_mul_right (nblk (leafBits C) + nblk C.P.lhat) (show C.P.tau ≤ C.P.L by have := Params.L_ge hP; omega)
    simp only [W, leafBits, List.length_range] at *; omega
  · simp only [Tree.down, hybOut]
    congr 1 <;> refine congrArg _ (funext fun i => ?_) <;> rw [range_map_getD _ _ i.isLt] <;> rfl

theorem imp_encSet (iv) (s : List (Nat × Nat)) :
    Imp (S := S) (α := List Block) s.length fun E : C.Ciph => (C.withE E).encSet iv s := by
  have h (k : C.Key) : Val S s.length fun E : C.Ciph => s.map fun tj => E.enc k (ivAdd iv tj.1 tj.2) :=
    (Val.list (f := fun (tj : Nat × Nat) (E : C.Ciph) => E.enc k (ivAdd iv tj.1 tj.2)) fun _ _ => Val.enc k _).mono
      (Nat.le_of_eq (Nat.mul_one _))
  exact (Imp.after (bits C.P.lam) h).congr fun _ => rfl

def slot (C : Ctx) (J n : Nat) (iv : Block) (sc : List (Nat × Nat) × Nat) : Prog PrpSig (List Block) :=
  if n * C.P.tau + sc.2 < J then unifSet sc.1
  else if n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau then mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) sc.1
  else C.encSet iv sc.1

theorem imp_slot (J n iv sc) : Imp sc.1.length fun E : C.Ciph => slot (C.withE E) J n iv sc := by
  unfold slot
  by_cases h1 : n * C.P.tau + sc.2 < J
  · exact ((Imp.const _).mono (Nat.zero_le _)).congr fun _ => ite_eq_left h1
  by_cases h2 : n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau
  · exact ((Imp.const _).mono (Nat.zero_le _)).congr fun _ => (ite_eq_right h1).trans (ite_eq_left h2)
  · exact (imp_encSet iv _).congr fun _ => (ite_eq_right h1).trans (ite_eq_right h2)

theorem imp_new (J) (mu : C.Mu) {sets : List (List (Nat × Nat))} {b} (hs : ∀ s ∈ sets, s.length ≤ b) (s : Cache C.P.M × Nat) :
    Imp (α := (Block × List (List Block)) × Cache C.P.M × Nat) (sets.length * b)
      fun E : C.Ciph => (C.withE E).prpHandler J (.new mu sets) s := by
  obtain ⟨c, n⟩ := s
  have := Imp.after (bits 128) fun ivpre =>
    Imp.after ((C.hash .H4 (C.zH4 ivpre mu) 128).simulate lazyRO c).noOracle fun r =>
      (Imp.mapList (l := sets.zipIdx) fun sc hsc => (imp_slot (C := C) J n r.1 sc).mono
        (hs _ (List.fst_mem_of_mem_zipIdx hsc))).bind fun bs => Imp.const (.pure ((ivpre, bs), r.2, n + 1))
  rw [List.length_zipIdx] at this
  exact this.congr fun E => by rw [prpHandler]; rfl

theorem fresh_up (E : C.Ciph) : ((C.withE E).fresh : Prog S _) = C.fresh.bind fun f => .pure (Tree.up E f) := by
  simp only [fresh, bind_eq, pure_eq, bind_assoc', pure_bind']; rfl

theorem fold_up (E : C.Ciph) (h) (uh : BitVec (3 * C.P.lam)) (l : List (Nat × List Block)) (f : Fresh C) :
    l.foldl ((C.withE E).patch h uh) (Tree.up E f) = Tree.up E (l.foldl (C.patch h uh) f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, ← Tree.up_patch, ih]

theorem sim_ro (E : C.Ciph) (J) {α} (p : Prog C.O α) (s : Cache C.P.M × Nat) :
    (p.lift fun q => ask (S := (C.withE E).MuSig) (.ro q)).simulate ((C.withE E).prpHandler J) s =
      p.simulate (S := C.O) (fun q s => C.prpHandler J (.ro q) s) s := by
  rw [simulate_lift]; congr 1; funext q ⟨c, n⟩; rw [simulate_ask]; rfl

theorem sim_fresh {σ} (h : Handler S PrpSig σ) (s : σ) : (C.fresh).simulate h s = C.fresh.bind fun f => .pure (f, s) := by
  have e (T : Sig) : (C.fresh : Prog T _) = (C.fresh (S := Sig.empty)).embed := (C.lift_fresh _).symm
  rw [e S, e PrpSig]
  exact pi_simulate_embed _ _ _

theorem viaCalls (hP : ParamsOK C.P) (hm : C.P.tau * C.muBlocks ≤ C.W) : ViaCalls C := fun h J => by
  have key (qs : TreeQ C × Cache C.P.M × Nat) :
      Imp (if C.isTree qs.1 then 2 * C.W else 0) fun E => viaPrp C E h J qs.1 qs.2 := by
    obtain ⟨q, s⟩ := qs
    cases q with
    | ro q =>
      refine (Imp.const (C.prpHandler J (.ro q) s)).congr fun E => ?_
      obtain ⟨c, n⟩ := s
      simp only [viaPrp, treeTo]
      rw [lift_ask, muHandler, simulate_ask]; rfl
    | tree mu δ =>
      have h1 := imp_new (C := C) J mu (sets := (C.level h δ).map (C.levelSet h)) (b := C.muBlocks)
        (fun s hs => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs; exact levelSet_length ..) s
      have := h1.bind fun r =>
        Imp.after ((C.hash .H4 (C.zH4 r.1.1 mu) 128).simulate (S := C.O) (fun q s => C.prpHandler J (.ro q) s) r.2) fun iv =>
        Imp.after ((C.uhash iv.1).simulate (S := C.O) (fun q s => C.prpHandler J (.ro q) s) iv.2) fun uh =>
        Imp.after C.fresh fun f => Val.bind (val_hybOut hP (h + 1) δ r.1.1 iv.1 uh.1
          (((C.level h δ).zip r.1.2).foldl (C.patch h uh.1) f)) (g := fun o _ => (o, uh.2)) fun _ => Imp.const _
      refine (this.mono ?_).congr fun E => ?_
      · have := Nat.mul_le_mul_right C.muBlocks (level_length (C := C) h δ)
        simp only [isTree, ite_true, List.length_map]; omega
      · simp only [viaPrp, treeTo, lift_bind, lift_pure]
        rw [lift_ask]
        simp only [muHandler, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind', fresh_up, sim_fresh]
        rw [simulate_ask]
        congr 1; funext r
        rw [sim_ro]; congr 1; funext iv
        rw [sim_ro]; congr 1; funext uh
        congr 1; funext f
        rw [← fold_up]; rfl
  obtain ⟨K, hK⟩ := Classical.axiomOfChoice key
  exact ⟨fun q s => K (q, s), fun q s => (hK (q, s)).2, fun q s => (hK (q, s)).1⟩

end Faest.Sep.Hybrid
