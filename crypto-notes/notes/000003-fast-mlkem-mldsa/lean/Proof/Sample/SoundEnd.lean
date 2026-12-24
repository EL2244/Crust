import Proof.Sample.SoundActs
/-! # The ends of paths, and the trace -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym
variable {z : Scene} {w : Way} {K : Know}

/-- The next head with the values of its variables 5 and 6, or the return. -/
def Acts.next (γ : Nat → Int) : Acts → Option (Nat × Int × Int)
  | .act _ r => r.next γ
  | .split f a l r => if ev γ 0 f ≤ a then l.next γ else r.next γ
  | .goto j k c _ => some (j, ev γ 0 k, ev γ 0 c)
  | _ => none

def upd (γ : Nat → Int) (k c : Int) (j : Nat) : Int := if j = 5 then k else if j = 6 then c else γ j

def RegIs (z : Scene) (w : Way) (l : Loc) (y : W) : Prop :=
  ∃ v, w.R.regs.get l = some v ∧ ∀ (cx : Ctx) x, cx.σ = z.σ → v.Is cx x → x = y

structure Done (z : Scene) (w : Way) : Prop where
  fine : Fine z.wd w.x.g z.σ w.R
  kept : ∀ l ∈ kept w.g, w.R.regs.get l = none
  shown : w.g.timed = true → (∀ f ∈ w.leaf.shown, z.FlagIs f) ∧ ∀ a ∈ w.R.leaks, a.isPub (w.pub w.leaf.shown) = true

def Ends (z : Scene) (w : Way) (heads : List Head) : Option (Nat × Int × Int) → Prop
  | some (j, k, c) => ∃ h t, heads[j]? = some h ∧ w.R.rip = .code h.pc ∧ (∀ e ∈ h.fixed, w.R.regs.get e.1 = some (valSV e.2)) ∧
      (∀ e ∈ h.lin, e.2.length ≤ 7 ∧ RegIs z w e.1 (BitVec.ofInt 64 (ev (upd z.γ k c) 0 e.2))) ∧ Pos c (z.S (z.t0 + t)) ∧
      MemOk w.g.entry z.wd.out z.tgt (z.S (z.t0 + t)) z.fin ∧ In k h.k ∧ In c h.c ∧
      8 * ev z.γ 0 w.h.left = 8 * (h.m * k + h.r) + (w.g.stride * t : Nat) ∧ (0 < t ∨ h.rank < w.h.rank)
  | none => ∃ t, ∃ c : Nat, (∀ (cx : Ctx) x, cx.σ = z.σ → w.R.rip.Is cx x → x = z.back) ∧
      RegIs z w w.g.sig.sp (z.sp + if w.g.a64 then 0 else 8) ∧ (w.g.a64 = false → w.R.regs.get Loc.mxcsr = some (.c 0x1fbf)) ∧
      RegIs z w w.g.sig.value (BitVec.ofNat 64 c) ∧ Pos c (z.S (z.t0 + t)) ∧
      MemOk w.g.entry z.wd.out z.tgt (z.S (z.t0 + t)) z.fin ∧ c ≤ 256 ∧ (c = 256 ∨ w.g.stride * (z.t0 + t) = 8 * z.total)

theorem ev_put {γ : Nat → Int} {f : Form} (k c : Form) (h : f.length ≤ 7) :
    ev γ 0 (put f k c) = ev (upd γ (ev γ 0 k) (ev γ 0 c)) 0 f := by
  simp only [put, ev_fadd, ev_fmul]
  match f, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ =>
    simp [ev, upd, Int.add_assoc]

theorem regIs_of (Z : z.Ok w) (k : KOk z w K) {l hints f} (h : ((w.R.regs.get l).bind (svForm K hints)).any (same64 f) = true) :
    RegIs z w l (BitVec.ofInt 64 (ev z.γ 0 f)) := by
  obtain ⟨g, hg, e⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨v, hv, hg⟩ := Option.bind_eq_some_iff.1 hg
  exact ⟨v, hv, fun cx x hc hx => by rw [same64_ev e]; exact svForm_sound Z k hg hc hx⟩

theorem regIs_equal (Z : z.Ok w) (k : KOk z w K) {l hints f} (h : ((w.R.regs.get l).bind (svForm K hints)).any (K.equal f) = true) :
    RegIs z w l (BitVec.ofInt 64 (ev z.γ 0 f)) := by
  obtain ⟨g, hg, e⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨v, hv, hg⟩ := Option.bind_eq_some_iff.1 hg
  refine ⟨v, hv, fun cx x hc hx => ?_⟩
  rw [svForm_sound Z k hg hc hx]
  rcases Bool.or_eq_true_iff.1 e with e | e
  · exact (same64_ev e).symm
  · have := k.within e
    rw [ev_fsub] at this
    congr 1; omega

theorem regsAre_sound (Z : z.Ok w) (k : KOk z w K) {a c} : ∀ {l hs}, regsAre w K a c l hs = true →
    ∀ e ∈ l, e.2.length ≤ 7 ∧ RegIs z w e.1 (BitVec.ofInt 64 (ev (upd z.γ (ev z.γ 0 a) (ev z.γ 0 c)) 0 e.2))
  | [], _, _, _, h => by cases h
  | (l, f) :: r, hs, h, e, he => by
    simp only [regsAre, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h.1.1, ev_put a c h.1.1 ▸ regIs_equal Z k h.1.2⟩
    · exact regsAre_sound Z k h.2 e he

theorem done_sound (k : KOk z w K) (h : done w K = true) :
    Done z w ∧ MemOk w.g.entry z.wd.out z.tgt (z.S (z.t0 + K.t)) z.fin := by
  simp only [done, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨fun l hl => ?_, fun s hs => (k.stores s hs).resolve_left (by rw [h1]; exact List.not_mem_nil)⟩, h3, fun t => ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hl
    exact k.seen j (h2 j (List.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1)) l hj
  · have := h4.resolve_left (by rw [t]; exact nofun)
    exact ⟨fun f hf => (k.flags f (this.1 f hf)).2, this.2⟩
  · obtain ⟨mc, m1, m2⟩ := k.mem
    rw [h1] at m1
    exact (show mc = z.fin from m1) ▸ m2

theorem KOk.fact (k : KOk z w K) {f s} (h : In (ev z.γ 0 f) s) : KOk z w { K with facts := (f, s) :: K.facts } :=
  { k with facts := fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h) (k.facts x) }

theorem acts_sound (Z : z.Ok w) {heads} : ∀ {a : Acts} {K}, KOk z w K → acts w heads a K = true →
    Done z w ∧ Ends z w heads (a.next z.γ)
  | .act a r, K, k, h => by
    simp only [acts] at h
    split at h
    · rename_i K' e; exact acts_sound Z (a := r) (act_sound Z k e) h
    · cases h
  | .split f a l r, K, k, h => by
    simp only [acts] at h
    split at h
    case h_2 => cases h
    rename_i s e
    rw [Bool.and_eq_true] at h
    have rg := k.range e
    simp only [Acts.next]
    split
    · rename_i c
      exact acts_sound Z (a := l) (k.fact (s := (s.1, a)) ⟨rg.1, c⟩) h.1
    · rename_i c
      exact acts_sound Z (a := r) (k.fact (s := (a + 1, s.2)) ⟨by simp only []; omega, rg.2⟩) h.2
  | .dead f, K, k, h => by
    simp only [acts] at h
    split at h
    case h_2 => cases h
    rename_i s e
    have := k.range e
    simp only [In, decide_eq_true_eq] at *; omega
  | .goto j a c hints, K, k, h => by
    simp only [acts] at h
    split at h
    case h_2 => cases h
    rename_i h' e
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    obtain ⟨d, m⟩ := done_sound k h1
    have := k.within h8
    simp only [ev_fsub, ev_fadd, ev_fmul, ev_cst Z.one, ← Int.natCast_mul] at this
    exact ⟨d, h', K.t, e, h2, h3, regsAre_sound Z k h4, k.posIs h5, m, k.within h6, k.within h7, by omega, h9⟩
  | .exit c hints, K, k, h => by
    simp only [acts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨d, m⟩ := done_sound k h1
    have r := k.within h7
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le r.1
    refine ⟨d, K.t, n, fun cx x hc hx => ?_, ?_, fun a => h4.resolve_left (by rw [a]; exact nofun), ?_, hn ▸ k.posIs h6, m, by omega, ?_⟩
    · obtain ⟨f, hf, e⟩ := (Option.any_eq_true _ _).1 h2
      rw [svForm_sound Z k hf hc hx, ← same64_ev e, ev_var, Z.link, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have := regIs_of Z k h3
      rw [ev_fadd, ev_var, ev_cst Z.one, Z.sp, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      cases e : w.g.a64 <;> rw [e] at this <;> exact this
    · have := regIs_of Z k h5
      rwa [hn, BitVec.ofInt_natCast] at this
    · rcases h8 with h8 | h8
      · have := k.within h8; omega
      · have := k.within h8
        have l := Z.left
        have t := Z.t0
        rw [ev_fsub, ev_fmul, ev_cst Z.one, ← Int.natCast_mul] at this
        rw [Nat.mul_add]; omega

theorem marks_get : ∀ {l : List Nat} {i}, ((marks l).get i).isSome = true → i ∈ l
  | [], _, h => by simp [marks] at h
  | a :: r, i, h => by
    rw [marks, Trie.get_set] at h
    split at h
    · subst i; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (marks_get h)

theorem taint_agree {x : Text} {β m β' m' σ τ} (X : x.Ok β m σ) (Y : x.Ok β' m' τ) : ∀ (l : List Nat) {t}, Agree t σ τ →
    Agree (taint x l t) σ τ
  | [], _, h => h
  | i :: r, t, h => by
    unfold taint
    split
    · exact taint_agree X Y r h
    · exact taint_agree X Y r h
    · exact taint_agree X Y r h
    rename_i s n1 n2 e
    refine taint_agree X Y r ?_
    cases c : s.atoms.all (·.isPub t)
    · exact h
    intro j hj
    rw [Bool.cond_true, Trie.get_set] at hj
    split at hj
    case isFalse => exact h j hj
    subst j
    have a := X.sat i s e
    have b := Y.sat i s e
    have ag := fun a ha => h.atom (List.all_eq_true.1 c a ha)
    cases s with
    | app f args k => exact (n1 _ _ _ rfl).elim
    | assert a => exact (n2 _ rfl).elim
    | op o p q r => exact Stmt.sat_agree (F := reads β m) (s := .op o p q r) a b ag i (Nat.le_refl _) (Nat.lt_succ_self _)
    | cat l => exact Stmt.sat_agree (F := reads β m) (s := .cat l) a b ag i (Nat.le_refl _) (Nat.lt_succ_self _)
    | sel p l => exact Stmt.sat_agree (F := reads β m) (s := .sel p l) a b ag i (Nat.le_refl _) (Nat.lt_succ_self _)

theorem pub_agree {β m β' m' σ τ} (X : w.x.Ok β m σ) (Y : w.x.Ok β' m' τ) {fl : List (Nat × Nat × Bool)}
    (h1 : ∀ i, i < w.h.lin.length → σ i = τ i) (h2 : ∀ f ∈ fl, σ f.1 = τ f.1) : Agree (w.pub fl) σ τ :=
  taint_agree X Y _ fun i hi => by
    rcases List.mem_append.1 (marks_get hi) with h | h
    · exact h1 i (List.mem_range.1 h)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h; exact h2 f hf

end PQ.Sample
