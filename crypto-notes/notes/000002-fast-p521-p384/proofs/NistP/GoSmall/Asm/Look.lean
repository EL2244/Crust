import NistP.GoSmall.Asm.Offset
/-! # Lookups: the proof of the checks of Check/Leaf.lean -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

variable {env : Env} {p : Program}

def K.Is (x : Nat → W) : K → W → Prop
  | .c v, w => w = v
  | .inp i, w => w = x i
  | .diff a b, w => w = x a - x b
  | .or a b, w => w = x a ||| x b
  | .high i k, w => w.toNat = (x i).toNat >>> (8 * k)
  | .byte i k, w => w.toNat = (x i).toNat >>> (8 * k) % 256
  | .top, _ => True

def Window.Holds (w : Window) (x : Nat → W) : Prop := (x w.i).toNat >>> w.lo % 2 ^ w.len = w.v

section
variable {x σ : Nat → W} {κ : Atom → K} (h : ∀ a, (κ a).Is x (a.eval σ))
include h

theorem catK_sound {w : Window} (hw : w.Holds x) : ∀ {l n}, catK w κ l = some n → catNat σ l = n
  | [], _, e => by cases e; rfl
  | s :: r, _, e => by
    have a := h s.src
    unfold catK at e
    split at e
    · rename_i q
      obtain ⟨m, b, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [q] at a
      rw [catNat, catK_sound hw b, show s.src.eval σ = _ from a]
    · rename_i q
      split at e
      · rename_i c
        obtain ⟨m, b, rfl⟩ := Option.map_eq_some_iff.1 e
        rw [q] at a
        rw [catNat, catK_sound hw b, show s.src.eval σ = _ from a, c.1, ← hw]
        congr 1
        refine Nat.eq_of_testBit_eq fun i => ?_
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases lt : i < s.len
        · simp only [lt, decide_true, Bool.true_and, show s.lo - w.lo + i < w.len by omega]; congr 1; omega
        · simp [lt]
      · cases e
    · cases e

theorem bytesK_sound {i} : ∀ {l k}, bytesK κ i l k = true → catNat σ l = (x i).toNat >>> (8 * k)
  | [], k, e => by
    rw [bytesK, beq_iff_eq] at e
    subst e
    exact (Nat.shiftRight_eq_zero _ _ (x i).isLt).symm
  | s :: r, k, e => by
    simp only [bytesK, Bool.and_eq_true, beq_iff_eq] at e
    have a := h s.src
    rw [e.1.2] at a
    rw [catNat, bytesK_sound e.2, e.1.1.1, e.1.1.2, show (s.src.eval σ).toNat = _ from a, Nat.mul_add, Nat.shiftRight_add]
    simp only [Nat.shiftRight_eq_div_pow]; omega

theorem sliceK_sound (l) : (sliceK κ l).Is x (catEval σ l) := by
  unfold sliceK
  split
  · trivial
  · rename_i s r
    have a := h s.src
    split
    · rename_i q
      split
      · rename_i c
        rw [q] at a
        simp only [K.Is, catEval, catNat, c.1, c.2, show (s.src.eval σ).toNat = _ from a, BitVec.toNat_ofNat, Nat.shiftRight_zero]; omega
      · trivial
    · split
      · rename_i c
        simp [K.Is, catEval, bytesK_sound h c]
      · trivial
    · trivial
end

theorem opK_sound {x o a b c u v w} (ha : K.Is x a u) (hb : K.Is x b v) (hc : K.Is x c w) : (opK o a b c).Is x (o.eval u v w) := by
  unfold opK
  split <;> try trivial
  · rw [show u = _ from ha, Op.eval]; split <;> assumption
  · rw [show u = _ from ha, show v = _ from hb, show w = _ from hc]; rfl
  · rw [show u = _ from ha, show v = _ from hb]; rfl
  · split
    · rename_i z; rw [show v = _ from hb, z]; simpa [Op.eval] using ha
    · trivial
  · rw [show u = _ from ha, show v = _ from hb]; rfl
  · split
    · rename_i z
      rw [show u = _ from ha, show v = _ from hb, Op.eval, if_pos z.2, K.Is, BitVec.toNat_ushiftRight]
      congr 1; omega
    · trivial

def Fits (x σ : Nat → W) (t : Trie K) : Prop := ∀ i k, t.get i = some k → k.Is x (σ i)

theorem Fits.set {x σ t i k} (h : Fits x σ t) (e : K.Is x k (σ i)) : Fits x σ (t.set i k) := fun j m g => by
  rw [Trie.get_set] at g
  split at g
  · cases g; subst_vars; exact e
  · exact h j m g

theorem Fits.atom {x σ t nIn} (h : Fits x σ t) (hi : ∀ i, i < nIn → σ i = x i) : ∀ a, (atomK nIn t a).Is x (a.eval σ)
  | .c _ => rfl
  | .n i => by
    unfold atomK
    dsimp only
    split
    · exact h i _ ‹_›
    · split
      exacts [hi i ‹_›, trivial]

theorem Fits.setAll {x σ i} : ∀ {l ks t}, Fits x σ t → (∀ e ∈ List.zip l ks, K.Is x e.2 (σ (i + e.1))) → Fits x σ (setAll i l ks t)
  | o :: l, k :: ks, t, h, e => Fits.setAll (l := l) (ks := ks) (t := t.set (i + o) k) (h.set (e (o, k) (.head _))) fun a m => e a (.tail _ m)
  | [], _, _, h, _ => h
  | _ :: _, [], _, h, _ => h

def Memo.Sound (F : Calls) (M : Memo) : Prop := ∀ n, n < 1024 → ∀ e, M.table.get n = some e → ∀ y : List W, y.getD M.a 0 = e.1 → y.getD M.b 0 = e.2.1 →
  ∀ z ∈ List.zip M.outs e.2.2, K.Is (y.getD · 0) z.2 ((F.fn 0 y).getD z.1 0)

theorem Memo.default_sound (F) : Memo.Sound F default := fun _ _ _ h => by cases h

theorem put_sound {x args k w} {y : List W} (h : ∀ i, K.Is x (List.getD args i .top) (y.getD i 0)) (e : K.Is (y.getD · 0) k w) : (K.put args k).Is x w := by
  cases k <;> try trivial
  · rw [show w = _ from e]; exact h _
  · rename_i a b
    unfold K.put
    dsimp only
    split
    · rename_i z
      have := h a
      rw [z] at this
      rw [show w = y.getD a 0 ||| y.getD b 0 from e, show y.getD a 0 = 0 from this]
      simpa using h b
    · trivial

theorem runK_sound {F x σ nIn w M} (hi : ∀ i, i < nIn → σ i = x i) (hw : Window.Holds w x) (hM : Memo.Sound F M) :
    ∀ l t, (∀ e ∈ l, Stmt.Sat F σ e.1 e.2) → Fits x σ t → Fits x σ (runK nIn w M l t)
  | [], _, _, h => h
  | (i, s) :: r, t, S, h => by
    have a := h.atom hi
    have s0 := S _ (.head _)
    cases s <;> unfold runK <;> refine runK_sound hi hw hM r _ (fun e m => S e (.tail _ m)) ?_
    · exact h.set (by rw [show σ i = _ from s0]; exact opK_sound (a _) (a _) (a _))
    · refine h.set ?_
      rw [show σ i = _ from s0]
      split
      · rename_i q; rw [catEval, catK_sound a hw q]; rfl
      · exact sliceK_sound a _
    · refine h.set ?_
      rw [show σ i = _ from s0]
      split
      · rename_i z _ _ _ q
        have := a z
        rw [q] at this
        rw [show z.eval σ = _ from this]; exact a _
      · trivial
    · rename_i f l n
      split
      · rename_i c
        obtain ⟨rfl, c⟩ := c
        have args (j) : K.Is x ((l.map (atomK nIn t)).getD j .top) ((l.map (·.eval σ)).getD j 0) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases l[j]?
          exacts [trivial, a _]
        refine h.setAll fun e m => ?_
        rw [s0 e.1 (by simpa using List.all_eq_true.1 c _ (List.of_mem_zip m).1)]
        unfold Memo.call at m
        split at m
        · rename_i u v qu qv
          split at m
          · rename_i en q
            split at m
            · rename_i z
              rw [List.zip_map_right] at m
              obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
              have hu := args M.a; have hv := args M.b
              rw [qu] at hu; rw [qv] at hv
              exact put_sound args (hM _ (by unfold Memo.key; omega) en q _ (hu.trans z.1.symm) (hv.trans z.2.symm) b mb)
            · simp at m
          · simp at m
        · simp at m
      · exact h
    · exact h

theorem live_sat {F σ} : ∀ (l : List Stmt) (d i), Sat F σ i l → ∀ e ∈ live l d i, e.2.Sat F σ e.1
  | [], _, _, _ => by simp [live]
  | s :: r, true :: d, i, h => live_sat r d _ h.2
  | s :: r, false :: d, i, h => List.forall_mem_cons.2 ⟨h.1, live_sat r d _ h.2⟩
  | s :: r, [], i, h => List.forall_mem_cons.2 ⟨h.1, live_sat r [] _ h.2⟩

/-- What the run says of result number outs[k]. -/
theorem run_out {F} {f : Fn} {w M t outs ks} {x : List W} (wf : wfBody f.nIn f.body = true) (hw : Window.Holds w (x.getD · 0)) (hM : Memo.Sound F M)
    (ht : Fits (x.getD · 0) (f.nodes F.fn x) t) (e : (f.pick outs).outs.map (atomK f.nIn (runK f.nIn w M (needed f outs) t)) = ks) :
    ∀ z ∈ List.zip outs ks, K.Is (x.getD · 0) z.2 ((f.eval F x).getD z.1 0) := fun z m => by
  have a := (runK_sound (f.nodes_in F x) hw hM _ _ (live_sat _ (deadOf (f.pick outs)) _ (f.nodes_sat F x wf)) ht).atom (f.nodes_in F x)
  rw [← e, Fn.pick, List.map_map, ← List.map_id outs, List.map_map, List.zip_map'] at m
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 m
  have := a (f.outs.getD o (.c 0))
  simp only [List.map_id, id, Function.comp, Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
  generalize f.outs[o]? = o at this ⊢
  cases o <;> exact this

theorem Memo.ok_sound {g : Fn} {M : Memo} (na : noAsserts g = true) (wf : wfBody g.nIn g.body = true) (h : M.ok g = true) : M.Sound (total g) := by
  simp only [Memo.ok, Memo.holds, Bool.and_eq_true, decide_eq_true_eq] at h
  intro n hn e he y ha hb
  have := allBelow_spec h.2 n hn
  rw [he, Option.all_some, beq_iff_eq] at this
  rw [show (total g).fn 0 y = g.eval (total g) y from noAsserts_eval na _ _ y]
  refine run_out wf (by simp [Window.Holds, Nat.mod_one]) (Memo.default_sound _) (Fits.set (Fits.set (fun _ _ q => by simp at q) ?_) ?_) this
  exacts [(g.nodes_in _ y _ h.1.1).trans ha, (g.nodes_in _ y _ h.1.2).trans hb]

theorem Look.ok_sound {L : Look} {ms} {f : Fn} (h : L.ok ms f = true) {F : Calls} (hM : ∀ M ∈ ms, Memo.Sound F M) (x : List W) : L.Holds x (f.eval F x) := by
  simp only [Look.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨wf, w⟩, h⟩ := h
  intro j hj lt k hk
  have sk : L.skip = 0 ∨ L.skip = 1 ∧ L.negate = none := by unfold Look.skip; cases L.negate <;> simp
  have h := allBelow_spec (allBelow_spec h j hj) (L.digit x j / 2 ^ L.skip) (by rcases sk with e | ⟨e, _⟩ <;> rw [e] <;> omega)
  rw [beq_iff_eq] at h
  have := run_out (x := x) wf (by
      simp only [Window.Holds, Look.digit, Nat.shiftRight_add]
      generalize _ >>> (16 * (j % 4)) = y
      rcases sk with e | ⟨e, _⟩ <;> rw [e]
      · simp
      · obtain ⟨n, e⟩ : ∃ n, L.width = n + 1 := ⟨L.width - 1, by omega⟩
        rw [e, Nat.add_sub_cancel, Nat.shiftRight_eq_div_pow, Nat.pow_succ 2 n, Nat.mul_comm, Nat.pow_one, Nat.mod_mul_right_div_self])
    (show Memo.Sound F (ms.getD j default) by
      rw [List.getD_eq_getElem?_getD]
      cases e : ms[j]?
      exacts [Memo.default_sound F, hM _ (List.mem_of_getElem? e)]) (fun _ _ q => by simp at q) h
    (L.out j k, L.want (L.digit x j / 2 ^ L.skip * 2 ^ L.skip) k) (by
      rw [List.zip_map']; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  unfold Look.want at this
  rcases sk with e | ⟨e, n⟩ <;> rw [e] at this
  · simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one] at this
    split <;> split at this <;> first | exact this | simp_all [K.Is]
  · simp only [n, Nat.pow_one, Nat.mul_div_cancel _ Nat.two_pos] at this ⊢
    exact this

theorem threeOk_sound (hl : Loaded env p) {entry groups limbs T} (h : threeOk p entry groups limbs T = true) :
    ∀ g ∈ groups, ∀ l ∈ limbs, Meets env p (threeCall p.data.length entry g l) (threeLook g).Holds := fun g hg l hl' => by
  simp only [threeOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨na, wf⟩, ms⟩, looks⟩, runs⟩ := h
  obtain ⟨j, r⟩ := allWith_spec runs l hl'
  obtain ⟨f, m, look⟩ := allWith_zip looks g hg
  unfold threeRuns at r
  split at r
  case h_2 => cases r
  rename_i c b e
  simp only [Bool.and_eq_true, beq_iff_eq] at r
  obtain ⟨⟨u, rfl⟩, r⟩ := r
  obtain ⟨k, r⟩ := allWith_spec r _ m
  refine ⟨_, underWith_sound hl (beq_iff_eq.1 r) (total T.body) (fun _ _ => trivial) fun v hv => ?_,
    Look.ok_sound look fun M hM => Memo.ok_sound na wf (ms M hM)⟩
  rw [List.mem_singleton.1 hv]
  exact check_use hl e (by rw [u]; nofun) (noAsserts_eval na _ _) fun x _ => noAsserts_pre na _ x

end NistP.GoSmall.Asm
