import Gyre.Async.Quantum.Proof.Hashed.Open
import Gyre.Async.Witness.Model.Stage
namespace Gyre.Async.Hashed.Play
open Gyre.Async Gyre.Async.Wit

def path {P A : Type} (D : Digs P A) : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | d + 1, ds, n => if n < 2 ^ d then path D d (ds.take (2 ^ d)) n ++ [tree D d (ds.drop (2 ^ d))]
      else path D d (ds.drop (2 ^ d)) (n - 2 ^ d) ++ [tree D d (ds.take (2 ^ d))]
def code (a : ℕ) (xs : List Z) : ℕ := xs.foldl (fun a x => 128 * a + x.val + 1) a
def dig : Digs ℕ Z := ⟨fun z d => 128 * Nat.pair (z.b + 4 * (z.i + 8 * (z.l + 8 * z.h))) d + z.part.val,
  fun z => code (1 + z.b + 4 * (z.i + 8 * (z.l + 8 * z.h))) z.frag, fun a b => Nat.pair a b + 1, fun _ _ _ _ e => Nat.pair e.2 (code 1 e.1)⟩
theorem code_snoc (a : ℕ) (xs : List Z) (x : Z) : code a (xs ++ [x]) = 128 * code a xs + x.val + 1 := by simp [code]
theorem le_code (a : ℕ) (xs : List Z) : a ≤ code a xs := by
  induction xs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton xs x ih => rw [code_snoc]; omega
theorem code_inj (a : ℕ) (xs : List Z) : ∀ ys, code a xs = code a ys → xs = ys := by
  have lt (x : Z) : x.val < 101 := ZMod.val_lt x
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys h
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys, y, rfl⟩
    · rfl
    · have := le_code a ys
      rw [List.concat_eq_append, code_snoc, show code a [] = a from rfl] at h
      omega
  | append_singleton xs x ih =>
    intro ys h
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys, y, rfl⟩
    · have := le_code a xs
      rw [code_snoc, show code a [] = a from rfl] at h
      omega
    · rw [List.concat_eq_append, code_snoc, code_snoc] at h
      have := lt x
      have := lt y
      rw [List.concat_eq_append, ih ys (by omega), ZMod.val_injective 101 (show x.val = y.val by omega)]
def shut : Opn ℕ Z := ⟨fun r => match r with
  | [] => []
  | lf :: _ => if lf.h ≤ lf.sid.n then rootOn dig lf.sid lf.b lf.i lf.l r else if lf.h = lf.sid.n + 1 then
      root lf.sid lf.b lf.i (129 + Encodable.encode ((lf.sid.members.zip r).filterMap fun y =>
        if y.1 ≠ lf.i ∧ y.2.l = 0 then some y.1 else none)) (tree dig (Plan.lg lf.sid.m) (totalDigs dig r)) else r,
  fun _ _ _ _ e => e, id⟩
variable (c : Ctx Z Z ℕ) (hs : List (Header ℕ Z))
def leavesOf (σ : St) (s : Sd) (b i l : ℕ) : List (Leaf ℕ Z) :=
  ((hs.findSome? fun H => if ((Ctx.rootOf H l).head?.any fun lf => decide (lf.sid = s ∧ lf.b = b ∧ lf.i = i)) then
    some (Ctx.rootOf H l) else none).or (σ.procs.findSome? fun x => x.mem.findSome? fun
      | .made s' l' (.deal H key item) => if l' = l ∧ H.b = b ∧ s' = s ∧ (x.joinedAt s).any (·.1 = i) then
          some (c.mkRoot s i H.prev H.N l key item) else none
      | _ => none)).getD []
def sumsOf (σ : St) (s : Sd) (b i : ℕ) : List (Leaf ℕ Z) :=
  ((hs.findSome? fun H => if ((H.roots.getD s.n []).head?.any fun lf => decide (lf.sid = s ∧ lf.b = b ∧ lf.i = i)) then
    some (H.roots.getD s.n []) else none).or (σ.procs.findSome? fun x => x.mem.findSome? fun
      | .dealt s' keys H => if H.b = b ∧ s' = s then ((x.joinedAt s).filter (·.1 = i)).map fun y =>
          totals c (c.weighs s i H) s i H.prev H.N keys y.2 else none
      | _ => none)).getD []
def ways (σ : St) (b : Local ℕ Z) : Way Z :=
  let on (s : Sd) n i : Way Z := ⟨fun l h => let r := leavesOf c hs σ s n i l
      path dig (Plan.lg s.m) (r.dropLast.map (leafDig dig)) (s.members.idxOf h) ++ r.getLast?.toList.map (dig.leaf · 0),
    fun l => (((sumsOf c hs σ s n i)[s.members.idxOf l]?.filter (·.l ≠ 0)).map (·.frag)).getD (.replicate (s.f + 1) 0),
    fun l => path dig (Plan.lg s.m) (totalDigs dig (sumsOf c hs σ s n i)) (s.members.idxOf l)⟩
  match b with
  | .deal (.forward s n i _) | .deal (.confirm s n i _) | .deal (.rebuild s n i _) | .deal (.relay s n i ..) => on s n i
  | .deal (.good s i H) => on s H.b i
  | _ => ⟨default, default, default⟩
def actR (au : ℕ → Signed ℕ Z → Bool) (x : Proc ℕ Z) (way : Way Z) : Local ℕ Z → Option (Res ℕ Z)
  | .deal a => dealing dig c au x way a
  | .arith (.mulSend s st salts) => mulSend dig c x s st salts
  | .arith (.mulKing s st js m) => mulKing dig c x s st js m
  | b => actK c .none au x b
def stepR (a : Ac) (σ : St) (k : St → Bool) : Bool :=
  match a with
  | .loc pid b => fN pid fun pid => fLocal b fun b => (σ.running pid).any fun x =>
      (actR c (authOf c σ.sigs) x (ways c hs σ b) b).any fun r => addK (hdFor b) (fPayNew (hdFor b)) fDigestNew σ pid x r k
  | .inject pid q m => stepK c .none (.inject pid q (shut.msg m)) σ k
  | .read pid w e => stepK c .none (.read pid w (shut.entry e)) σ k
  | a => stepK c .none a σ k
def runR (acts : List Ac) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun a _ ih σ k => stepR c hs a σ fun τ => ih τ k) acts
def playR (ps : List (St → List Ac)) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun p _ ih σ k => fN σ.net.length fun n => runR c hs (p σ) σ fun σ1 =>
    runR c hs (sendsNew σ1) σ1 fun σ2 => runR c hs (arrivalsAll n σ2) σ2 fun τ => ih τ k) ps

variable {c hs} {σ τ : St} {k : St → Bool}
theorem actR_eq (au x way b) : actR c au x way b = act dig c .none au x way b := by
  rcases b with _ | b | _ | _ | _ | _ | _ | _
  case arith => cases b <;> simp only [actR, act, actK_eq]
  all_goals simp only [actR, act, actK_eq]
theorem stepR_step {a : Ac} (h : stepR c hs a σ k = true) : ∃ way a τ, step dig c way a σ = some τ ∧ k τ = true := by
  have other (a : Ac) (ha : ∀ pid b, a ≠ .loc pid b) (h : stepK c .none a σ k = true) :
      ∃ way a τ, step dig c way a σ = some τ ∧ k τ = true := by
    rw [stepK_eq] at h
    obtain ⟨τ, e, hk⟩ := (Option.any_eq_true _ _).1 h
    refine ⟨⟨default, default, default⟩, a, τ, ?_, hk⟩
    cases a <;> first | exact e | exact absurd rfl (ha _ _)
  cases a with
  | loc pid b =>
    simp only [stepR, fN_eq, fLocal_eq, fI, hdFor_eq, fPayNew_eq, fDigestNew_eq, addK_eq, actR_eq, Option.any_eq_true] at h
    obtain ⟨x, hx, r, hr, hk⟩ := h
    exact ⟨_, .loc pid b, _, by simp only [step, hx, Option.bind_some]; exact congrArg _ hr, hk⟩
  | _ =>
    simp only [stepR] at h
    exact other _ (fun _ _ e => by cases e) h
variable {R : St → Prop} (hR : ∀ way a τ τ', R τ → step dig c way a τ = some τ' → R τ')
include hR
theorem runR_inv {acts : List Ac} (hσ : R σ) (h : runR c hs acts σ k = true) : ∃ τ, R τ ∧ k τ = true := by
  induction acts generalizing σ with
  | nil => exact ⟨σ, hσ, h⟩
  | cons a t ih =>
    obtain ⟨way, a, τ, e, hk⟩ := stepR_step (show stepR c hs a σ (fun τ => runR c hs t τ k) = true from h)
    exact ih (hR way a σ τ hσ e) hk
theorem playR_inv {ps : List (St → List Ac)} (hσ : R σ) (h : playR c hs ps σ k = true) : ∃ τ, R τ ∧ k τ = true := by
  induction ps generalizing σ with
  | nil => exact ⟨σ, hσ, h⟩
  | cons p t ih =>
    obtain ⟨σ1, h1, h⟩ := runR_inv hR hσ h
    obtain ⟨σ2, h2, h⟩ := runR_inv hR h1 h
    obtain ⟨τ, h3, h⟩ := runR_inv hR h2 h
    exact ih h3 h
omit hR
def Goes (c : Ctx Z Z ℕ) : St → Prop := Relation.ReflTransGen (fun σ σ' => ∃ way a, step dig c way a σ = some σ') .init
theorem play_runs {ps : List (St → List Ac)} (h : playR c hs ps .init k = true) : ∃ σ, Goes c σ ∧ k σ = true :=
  playR_inv (fun way a _ _ h1 h2 => h1.tail ⟨way, a, h2⟩) .refl h
theorem graft_step {way a τ'} (h : Idle σ.procs.length τ) (e : step dig c way a τ = some τ') :
    Idle σ.procs.length τ' ∧ step dig c way (shiftNet σ.net.length a) (graft σ τ) = some (graft σ τ') := by
  cases a with
  | loc pid b =>
    have hau : c.auth (graft σ τ) = c.auth τ := rfl
    simp only [step, shiftNet, Option.bind_eq_some_iff, Option.map_eq_some_iff, hau] at e ⊢
    obtain ⟨x, hx, r, hr, rfl⟩ := e
    obtain ⟨hk, hx'⟩ := running_graft h hx
    exact ⟨(add_graft h hk x r).1, x, hx', r, hr, (add_graft h hk x r).2⟩
  | _ =>
    simp only [step] at e
    exact step_graft h e
def At (c : Ctx Z Z ℕ) (n : ℕ) (top : Sigs) (σ : St) : Prop :=
  Goes c σ ∧ σ.procs.length = n ∧ σ.sigs.take top.length = top
noncomputable def playFrom (c : Ctx Z Z ℕ) (hs : List (Header ℕ Z)) (n : ℕ) (top : Sigs) (ps : List (St → List Ac))
    (t : St → Bool) : Bool := playR c hs ps (fresh n (top ++ (Classical.epsilon (At c n top)).sigs.drop top.length)) t
theorem from_runs {n top ps} (h0 : ∃ σ, At c n top σ) (h : playFrom c hs n top ps k = true) :
    ∃ σ τ, k τ = true ∧ Idle σ.procs.length τ ∧ Goes c (graft σ τ) := by
  obtain ⟨hr, hk, ht⟩ := Classical.epsilon_spec h0
  unfold playFrom at h
  generalize Classical.epsilon (At c n top) = σ at h hr hk ht
  subst hk
  have e : top ++ σ.sigs.drop top.length = σ.sigs := by
    conv_lhs => rw [← ht]
    rw [List.length_take, List.drop_eq_drop_min, Nat.min_assoc, Nat.min_self, ← List.drop_eq_drop_min]
    exact List.take_append_drop _ _
  rw [e] at h
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := playR_inv (R := fun τ => Idle σ.procs.length τ ∧ Goes c (graft σ τ))
    (fun way a τ τ' h1 h2 => ⟨(graft_step h1.1 h2).1, h1.2.tail ⟨way, _, (graft_step h1.1 h2).2⟩⟩)
    ⟨by simp [Idle, fresh], by simpa [graft, fresh] using hr⟩ h
  exact ⟨σ, τ, h3, h1, h2⟩
theorem at_first {n top ps} (h : playR c hs ps .init (endsWith n top) = true) : ∃ σ, At c n top σ :=
  (play_runs h).imp fun _ h => ⟨h.1, of_decide_eq_true h.2⟩
theorem at_next {n n' top top' ps} (h0 : ∃ σ, At c n top σ) (h : playFrom c hs n top ps (endsWith n' top') = true) :
    ∃ σ, At c n' top' σ := by
  obtain ⟨σ, τ, h2, h3, h4⟩ := from_runs h0 h
  have h2 := of_decide_eq_true h2
  refine ⟨_, h4, ?_, h2.2⟩
  have := h3.le
  simp only [graft, List.length_append, List.length_drop]
  omega
end Gyre.Async.Hashed.Play
