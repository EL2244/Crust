import Model.SK.Good
import Model.SK.Guards
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}

/-- The inputs of a draw (specs/moulin-quorum.md, section 3): the party, kind, nw, the period and the source bytes. -/
abbrev Drawn := Party × Nat × Bool × Nat × Y
noncomputable def RCmd.drawn : RCmd K → Option Drawn
  | .task p hd _ per seed => some (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), per, seed)
  | _ => none
/-- **No hit**: the adversary clones no process, and gives no party the inputs of a draw twice (l lists those so far). It may know
and choose them: a known draw that is new is no hit, and a repeat in a later period gives a new nonce (specs/moulin-majority.md,
section 15). -/
def Once {α : Type} : List Drawn → Prog (RCmd K) (RAns K) α → Prop
  | _, .ret _ => True
  | l, .ask q k => (∀ h, q ≠ .copy h) ∧ (∀ d, q.drawn = some d → d ∉ l) ∧ ∀ a, Once (q.drawn.toList ++ l) (k a)
  | l, .coin _ k => ∀ b, Once l (k b)
def NoHit {α : Type} (A : RAdv K α) : Prop := ∀ E, Once [] (A E)
end E2E.RO

namespace E2E.SK.G
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L
variable {K : Kem1} {U : Setup} {named : Bool} {q : RCmd K} {s t : RWorld K}

theorem eff_at (h : Eff U named q s t) (nc : ∀ h, q ≠ .copy h) {j : Nat} {X : RProc K} (m : t.procs[j]? = some X) :
    (∃ P, s.procs[j]? = some P ∧ L.Fix P X) ∨
      ∃ per seed, q = .task X.p X.hd X.name per seed ∧ t.procs = s.procs ++ [X] ∧ j = s.procs.length := by
  have same : t.procs = s.procs → ∃ P, s.procs[j]? = some P ∧ L.Fix P X := fun a => ⟨X, a ▸ m, .refl X⟩
  have set : ∀ {h P P'}, s.procs[h]? = some P → L.Fix P P' → t.procs = s.procs.set h P' → ∃ P, s.procs[j]? = some P ∧ L.Fix P X :=
    fun {h P P'} hP fx a => by
      by_cases c : h = j
      · subst c; rw [a, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1] at m; cases m; exact ⟨P, hP, fx⟩
      · rw [a, List.getElem?_set_ne c] at m; exact ⟨X, m, .refl X⟩
  cases h with
  | same a => exact .inl (same a)
  | approve _ _ _ _ a => exact .inl (same a)
  | copy h P e => exact absurd e (nc h)
  | task P per seed e _ _ _ _ _ _ a =>
    have m' := m
    rw [a] at m'
    by_cases c : j < s.procs.length
    · exact .inl ⟨X, List.getElem?_append_left c ▸ m', .refl X⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt c)] at m'
      have l := (List.getElem?_eq_some_iff.1 m').1
      cases List.mem_singleton.1 (List.mem_of_getElem? m')
      exact .inr ⟨per, seed, e, a, by simp at l; omega⟩
  | put _ _ _ hP sm a => exact .inl (set hP sm.fix a)
  | first _ _ _ _ _ _ _ hP _ fx _ _ _ _ a => exact .inl (set hP fx a)
  | emit _ _ _ _ _ _ _ hP _ fx _ _ _ _ _ _ a => exact .inl (set hP fx a)
  | fail _ _ _ _ _ hP _ sm _ _ _ a => exact .inl (set hP sm.fix a)
  | begin _ _ _ _ _ _ _ _ _ _ hP _ fx _ _ _ _ _ _ _ _ _ _ _ a => exact .inl (set hP fx a)

noncomputable def drawOf (P : RProc K) (per : Nat) (seed : Y) : Drawn :=
  (P.p, P.hd.byte, decide (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc), per, seed)
structure WI (U : Setup) (named : Bool) (l : List Drawn) (s : RWorld K) (b : ISt K) : Prop where
  j : J U s b
  w : W U s
  own : ∀ P ∈ s.procs, ∃ per seed, Own b P per seed ∧ drawOf P per seed ∈ l
  uniq : ∀ (i j : Nat) (P Q : RProc K), s.procs[i]? = some P → s.procs[j]? = some Q → P.p = Q.p → P.nonce = Q.nonce → i = j
  r : RInv U named (fun _ _ _ => True) s
theorem WI.holds {l b} (I : WI U named l s b) : HoldsGood U s := fun hd rid o => by
  obtain ⟨i0, h0⟩ := List.exists_mem_of_ne_nil _ o.1
  have ok : HeadOk U hd := I.r.heads hd rid i0 (o.2.imp (fun ⟨r, th, a⟩ => ⟨r, th, a i0 h0⟩) fun a => a i0 h0)
  obtain ⟨i, hb⟩ : ∃ i, i ∈ bearers U hd := by
    unfold bearers; split
    · obtain ⟨j, hj, e⟩ := quorum_honest U ok.quorum; exact ⟨_, mem_hon hj e⟩
    · exact ⟨i0, h0⟩
  have hi := bearers_sub U hb
  have : ∃ h P, Holds s rid i h P ∧ P.hd = hd := by
    rcases o.2 with ⟨r, th, a⟩ | a
    · obtain ⟨h, P, x, y, _⟩ := I.w.tag _ _ _ _ _ (a i hi); exact ⟨h, P, x, y⟩
    · obtain ⟨h, P, x, y, _⟩ := I.w.fl _ _ _ (a i hi); exact ⟨h, P, x, y⟩
  obtain ⟨h, P, x, y⟩ := this
  exact ⟨i, hb, h, P, x.1, x.2.1, y, x.2.2.1, x.2.2.2, fun h' Q a _ b c => I.uniq _ _ _ _ a x.1 b c⟩
theorem own_eq {b : ISt K} (h : Inv b) {P Q : RProc K} {per seed per' seed'} (a : Own b P per seed) (c : Own b Q per' seed')
    (n : P.nonce = Q.nonce) : drawOf P per seed = drawOf Q per' seed' := by
  obtain ⟨e, x⟩ := a; obtain ⟨e', y⟩ := c
  have z := h.inj _ _ _ _ _ _ _ x (n ▸ y)
  injection z with z1 z2
  injection z1 with z1
  injection z2 with y1 y2 y3 y4
  unfold drawOf; rw [y2, z1, y1, y3, y4]

section
variable {cd : Codec} {nk cm : Nat} {kem real : Bool}
local notation "ST" => Sys.step (boxISys K cd nk cm kem real)
attribute [local irreducible] rctrl in
theorem via_hr (cap : Caps) (E : Env) (np : Nat) {α : Type} (T : Prog (RCmd K) (RAns K) α) {l : List Drawn} (hT : Once l T)
    (s : RWorld K) (σ : (boxISys K cd nk cm kem real).σ) (I : WI U named l s σ.1) :
    Hr ST (fun r _ => HoldsGood U r.2) (T.via (rctrl U cap E np named) s) σ := by
  induction T generalizing l s σ with
  | ret x => exact I.holds
  | coin d k ih => exact fun x => ih x (hT x) s σ I
  | ask q k ih =>
    refine (step_hr cap E np s I.j q).bind fun r u ⟨ef, af, j, ow⟩ => ?_
    have wp := wake_procs s q
    have old : ∀ {i P X}, (s.wake q).procs[i]? = some P → L.Fix P X → ∃ per seed, Own u.1 X per seed ∧ drawOf X per seed ∈ l :=
      fun {i P X} a f => by
        obtain ⟨per, seed, o, d⟩ := I.own P (List.mem_of_getElem? (wp ▸ a))
        have := o.aft af
        obtain ⟨f1, f2, _, _, f5⟩ := f
        exact ⟨per, seed, by unfold N.Own at *; rw [f1, f2, f5]; exact this, by unfold drawOf at *; rw [f1, f2]; exact d⟩
    have fresh : ∀ {i P X Z per seed}, (s.wake q).procs[i]? = some P → L.Fix P X → q = .task Z.p Z.hd Z.name per seed →
        r.2.procs = (s.wake q).procs ++ [Z] → X.nonce ≠ Z.nonce := fun {i P X Z per seed} a f e b n => by
      obtain ⟨per', seed', o, d⟩ := old a f
      rw [own_eq af.inv o (ow Z _ _ _ per seed e (wp ▸ b)) n] at d
      exact hT.2.1 _ (by rw [e]; rfl) d
    refine ih r.1 (hT.2.2 r.1) r.2 u ⟨j, (I.w.wake q).step ef, fun X m => ?_, fun i i' X Z a b c n => ?_,
      (I.r.wake q).step (fun _ _ _ _ => trivial) ef⟩
    · obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 m
      rcases eff_at ef hT.1 a with ⟨P, x, f⟩ | ⟨per, seed, e, x, _⟩
      · obtain ⟨per, seed, o, d⟩ := old x f
        exact ⟨per, seed, o, List.mem_append_right _ d⟩
      · exact ⟨per, seed, ow X _ _ _ per seed e (wp ▸ x), List.mem_append_left _ (by rw [e]; exact List.mem_cons_self)⟩
    · rcases eff_at ef hT.1 a with ⟨P, x, f⟩ | ⟨_, _, e, x, y⟩ <;> rcases eff_at ef hT.1 b with ⟨Q, x', f'⟩ | ⟨_, _, e', x', y'⟩
      · exact I.uniq _ _ P Q (wp ▸ x) (wp ▸ x') (f.1.symm.trans (c.trans f'.1)) (f.2.2.2.2.symm.trans (n.trans f'.2.2.2.2))
      · exact absurd n (fresh x f e' x')
      · exact absurd n.symm (fresh x' f' e x)
      · exact y.trans y'.symm
end

theorem _root_.E2E.RO.nohit_le (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (hA : NoHit A) :
    rplay U cap np named (fun _ => True) A fin (boxISys K cd nk cm true false) ≤
      rplay U cap np named (HoldsGood U) A fin (boxISys K cd nk cm true false) := by
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  exact (via_hr cap E np (A E) (hA E) {} v ⟨⟨inv_init hv, fun _ m => nomatch m⟩, W.init, fun _ m => (nomatch m),
    fun _ _ _ _ m => (nomatch m), RInv.init⟩).E_le fun x t w => prem_le _ _ (fun _ => w) _

theorem _root_.E2E.RO.nohit_borne (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (hA : NoHit A) :
    rplay U cap np named (fun _ => True) A fin (boxISys K cd nk cm true false) ≤
      rplay U cap np named (Borne U) A fin (boxISys K cd nk cm true false) :=
  Rat.le_trans (nohit_le cd U cap np nk cm named A fin hA) (hopGood K cd U cap np nk cm named α A fin).1

end E2E.SK.G
