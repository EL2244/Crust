import Selection.Spec.Toy
import Selection.Proof.Single.Defs
import Faest.Proof.GF
import Faest.Proof.ProbAtMost
/-! Signatures of the small scheme verify, and its oracles behave as described. -/
namespace Selection.Single
open Faest Scheme Toy
open Faest.Prog hiding pure bind

section General
variable {S : Scheme} {α β : Type}

def fix (F : S.Functions) (p : Prog S.All α) : P0 α := p.lift (S := S.All) (S' := Sig.empty) fun q => .pure (F q)

def Agrees (F : S.Functions) (f : S.Others) (c : Cache S) : Prop :=
  (∀ q, F (.other q) = f q) ∧ (∀ j x y, c.g.lookup (j, x) = some y → F (.g j x) = y) ∧
  ∀ ι μ ctr y, c.last.lookup (ι, μ, ctr) = some y → F (.last ι μ ctr) = y

theorem lookup_cons_of {κ ν : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × ν)} {a b : κ} {x y : ν}
    (hn : l.lookup a = none) (h : l.lookup b = some y) : ((a, x) :: l).lookup b = some y := by
  have : (b == a) = false := by
    cases e : b == a
    · rfl
    · rw [eq_of_beq e, hn] at h; cases h
  rw [List.lookup_cons, this]; exact h

/-- What holds for all functions that extend the cache holds under lazy sampling. -/
theorem all_run {P : α → Prop} (f : S.Others) (p : Prog S.All α) (c : Cache S)
    (h : ∀ F, Agrees F f c → All P (fix F p)) : All (fun r => P r.1) (run f p c) := by
  induction p generalizing c with
  | pure a =>
    exact h (fun | .other q => f q
                 | .g j x => (c.g.lookup (j, x)).getD 0
                 | .last ι μ ctr => (c.last.lookup (ι, μ, ctr)).getD 0)
      ⟨fun _ => rfl, fun _ _ _ e => by simp [e], fun _ _ _ _ e => by simp [e]⟩
  | unif n k ih => exact fun i => ih i c fun F hF => h F hF i
  | query q k ih =>
    refine all_bind.2 ?_
    cases q with
    | other q => exact ih _ c fun F hF => hF.1 q ▸ h F hF
    | g j x =>
      simp only [rom, Scheme.lazy]
      split
      next y e => exact ih _ c fun F hF => hF.2.1 j x y e ▸ h F hF
      next e =>
        intro i
        refine ih _ _ fun F hF => ?_
        rw [← hF.2.1 j x _ (List.lookup_cons_self ..)]
        exact h F ⟨hF.1, fun _ _ _ e' => hF.2.1 _ _ _ (lookup_cons_of e e'), hF.2.2⟩
    | last ι μ ctr =>
      simp only [rom, Scheme.lazy]
      split
      next y e => exact ih _ c fun F hF => hF.2.2 ι μ ctr y e ▸ h F hF
      next e =>
        intro i
        refine ih _ _ fun F hF => ?_
        rw [← hF.2.2 ι μ ctr _ (List.lookup_cons_self ..)]
        exact h F ⟨hF.1, hF.2.1, fun _ _ _ _ e' => hF.2.2 _ _ _ _ (lookup_cons_of e e')⟩

def withDigest {n : Nat} (F : S.Functions) (H : Bits → BitVec n) : (q : MsgQ S) → (S.MsgSig n).R q
  | .fn q => F q
  | .digest msg => H msg

def fixMsg {n : Nat} (F : S.Functions) (H : Bits → BitVec n) (p : Prog (S.MsgSig n) α) : P0 α :=
  p.lift (S := S.MsgSig n) (S' := Sig.empty) fun q => .pure (withDigest F H q)

theorem all_digest {n : Nat} {P : α → Prop} (F : S.Functions) (p : Prog (S.MsgSig n) α) (s : List (Bits × BitVec n))
    (h : ∀ H, (∀ x y, s.lookup x = some y → H x = y) → All P (fixMsg F H p)) :
    All (fun r => P r.1) (fix F (p.simulate (S.lazyDigest n) s)) := by
  induction p generalizing s with
  | pure a => exact h (fun x => (s.lookup x).getD 0) fun _ _ e => by simp [e]
  | unif n k ih => exact fun i => ih i s fun H hH => h H hH i
  | query q k ih =>
    cases q with
    | fn q => exact ih _ s h
    | digest x =>
      simp only [simulate_query, lazyDigest]
      split
      next y e => exact ih _ s fun H hH => hH x y e ▸ h H hH
      next e =>
        intro i
        refine ih _ _ fun H hH => ?_
        rw [← hH x _ (List.lookup_cons_self ..)]
        exact h H fun _ _ e' => hH _ _ (lookup_cons_of e e')

theorem probROM_of_all (f : S.Others) (p : Prog S.All Bool) (b : Bool)
    (h : ∀ F : S.Functions, (∀ q, F (.other q) = f q) → All (· = b) (fix F p)) :
    S.probROM f p = if b then 1 else 0 := by
  rw [probROM_eq, expect_congr_on (all_run (P := (· = b)) f p {} fun F hF => h F hF.1)
    (g := fun _ => if b then 1 else 0) fun a e => by rw [e, ind_bool], expect_const]

theorem fix_bind (F : S.Functions) (p : Prog S.All α) (g : α → Prog S.All β) :
    fix F (p.bind g) = (fix F p).bind fun a => fix F (g a) := lift_bind ..
theorem fix_pure (F : S.Functions) (a : α) : fix F (.pure a) = .pure a := rfl
theorem fix_query (F : S.Functions) (q) (g : S.All.R q → Prog S.All α) : fix F (.query q g) = fix F (g (F q)) := rfl

theorem lift_vec {T T' : Sig} (g : (q : T.Q) → Prog T' (T.R q)) (p : Prog T α) (m : Nat) :
    (vec p m).lift g = vec (p.lift g) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vec, ih]

end General

variable {lam h k d γ : Nat}
local notation "𝓢" => scheme lam h k d γ

theorem lift_element {T T' : Sig} (g : (q : T.Q) → Prog T' (T.R q)) : (element lam).lift g = element lam := rfl

theorem phi_some (ch : BitVec h) (r w : GF lam) : (𝓢).phi (some ch) #v[r, w] = [r + embed lam ch * w] := by
  show [1 * r + (embed lam ch * w + 0)] = _
  rw [GF.one_mul, GF.add_zero]

theorem pre_eq (w : Vector (GF lam) 1) : (𝓢).others ((𝓢).pre () w) =
    (element lam : Prog (𝓢).All _).bind fun r => (vec (element lam) k).bind fun a =>
      .query (.other (.mk 0 r)) fun (pub : GF lam) => .pure (pub, a, #v[r, w[0]]) := by
  simp only [others, bind_eq, lift_bind, lift_vec, lift_element]; rfl

theorem challenge_eq (pub : GF lam) (a : Vector (GF lam) k) (μ : Bits) : (𝓢).challenge pub a μ =
    ((𝓢).chain pub a (List.finRange d) (vecBits a)).bind fun v =>
      .query (.last (v ++ toBits pub.val) μ (0 : Fin 1)) fun (ch : BitVec h) => .pure (#v[ch], some ch) := by
  simp only [challenge, inp, bind_eq, bind_assoc']; rfl

theorem signer_eq (μ : Bits) : (signer μ () : Prog (𝓢).All _) =
    .query (.other .secret) fun (w : GF lam) => (element lam).bind fun r => (vec (element lam) k).bind fun a =>
      .query (.other (.mk 0 r)) fun (pub : GF lam) =>
        ((𝓢).chain pub a (List.finRange d) (vecBits a)).bind fun v =>
          .query (.last (v ++ toBits pub.val) μ (0 : Fin 1)) fun (ch : BitVec h) =>
            .pure (μ, pub, a, r + embed lam ch * w) := by
  show Prog.query _ _ = _
  refine congrArg _ (funext fun w => ?_)
  show ((𝓢).others ((𝓢).pre () #v[w])).bind _ = _
  rw [pre_eq]
  simp only [bind_assoc', query_bind, pure_bind', fin, bind_eq, challenge_eq]
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  exact congrArg (fun z : List (GF lam) => Prog.pure (μ, _, _, z.headD 0)) (phi_some ..)

def chainWith (F : (𝓢).Functions) (pub : GF lam) : List (Fin d) → Bits → Bits
  | [], v => v
  | j :: js, v => chainWith F pub js (toBits (n := γ) (F (.g j (v ++ toBits pub.val))))

/-- The challenge for fixed functions. -/
def chWith (F : (𝓢).Functions) (pub : GF lam) (a : Vector (GF lam) k) (μ : Bits) : BitVec h :=
  F (.last (chainWith F pub (List.finRange d) (vecBits a) ++ toBits pub.val) μ (0 : Fin 1))

theorem fix_chain (F : (𝓢).Functions) (pub a js v) : fix F ((𝓢).chain pub a js v) = .pure (chainWith F pub js v) := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih => exact ih _

theorem check_eq (μ : Bits) (pub : GF lam) (a : Vector (GF lam) k) (z : GF lam) : (𝓢).check () μ (pub, a, z) =
    ((𝓢).chain pub a (List.finRange d) (vecBits a)).bind fun v =>
      .query (.last (v ++ toBits pub.val) μ (0 : Fin 1)) fun (ch : BitVec h) =>
        .query (.other (.mk ch z)) fun (y : GF lam) => .pure (decide (y = pub)) := by
  simp only [check, bind_eq, lift_bind]
  congr 1
  generalize List.finRange d = js
  generalize vecBits a = v
  induction js generalizing v with
  | nil => rfl
  | cons j js ih => exact congrArg (Prog.query _) (funext fun _ => ih _)

theorem fix_check (F : (𝓢).Functions) (μ pub a z) : fix F ((𝓢).check () μ (pub, a, z)) =
    .pure (decide (F (.other (.mk (chWith F pub a μ) z)) = pub)) := by
  rw [check_eq, fix_bind, fix_chain]; rfl

theorem fix_challenge (F : (𝓢).Functions) (pub a μ) : fix F ((𝓢).challenge pub a μ) =
    .pure (#v[chWith F pub a μ], some (chWith F pub a μ)) := by
  rw [challenge_eq, fix_bind, fix_chain]; rfl

theorem embed_zero : embed lam (0 : BitVec h) = 0 := congrArg GF.mk (by simp)

theorem world_mk (w : GF lam) (E : GF lam → GF lam) (ch : BitVec h) (r : GF lam) :
    (world w E : (𝓢).Others) (.mk ch (r + embed lam ch * w)) = (world w E : (𝓢).Others) (.mk 0 r) := by
  simp only [world, embed_zero, GF.add_assoc, GF.add_self, GF.zero_mul]

theorem fix_signer (F : (𝓢).Functions) (μ : Bits) :
    All (fun o => ∃ r a, o = (μ, F (.other (.mk 0 r)), a,
      r + embed lam (chWith F (F (.other (.mk 0 r))) a μ) * F (.other .secret))) (fix F (signer μ ())) := by
  simp only [signer_eq, fix_query, fix_bind, fix_chain, pure_bind', fix_pure]
  exact all_bind.2 (all_of_forall (fun r => all_bind.2 (all_of_forall (fun a => ⟨r, a, rfl⟩) _)) _)

theorem check_true {w E} {F : (𝓢).Functions} (hF : ∀ q, F (.other q) = world w E q) (μ r a) :
    fix F ((𝓢).check () μ (F (.other (.mk 0 r)), a,
      r + embed lam (chWith F (F (.other (.mk 0 r))) a μ) * F (.other .secret))) = .pure true := by
  rw [fix_check, hF .secret, hF (.mk _ (_ + _)), hF (.mk 0 r)]
  exact congrArg _ (decide_eq_true (world_mk ..))

theorem fix_signer_wins {w E} {F : (𝓢).Functions} (hF : ∀ q, F (.other q) = world w E q) (μ : Bits) :
    All (· = true) (fix F ((signer μ ()).bind fun o => (𝓢).check () o.1 o.2)) := by
  rw [fix_bind]
  refine (fix_signer F μ).bind ?_
  rintro _ ⟨r, a, rfl⟩
  rw [check_true hF]; rfl

theorem signer_wins (w : GF lam) (E : GF lam → GF lam) (μ : Bits) (c : Cache (𝓢)) :
    All (fun r => r.1 = true) (run (world w E) ((signer μ ()).bind fun o => (𝓢).check () o.1 o.2) c) :=
  all_run (P := (· = true)) _ _ c fun _ hF => fix_signer_wins hF.1 μ

/-- The last hash, read through a digest. -/
def through {n : Nat} (F : (𝓢).Functions) (H : Bits → BitVec n) : (𝓢).Functions
  | .last ι μ ctr => F (.last ι (toBits (H μ)) ctr)
  | q => F q

theorem chainWith_through {n : Nat} (F : (𝓢).Functions) (H : Bits → BitVec n) (pub js v) :
    chainWith (through F H) pub js v = chainWith F pub js v := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih => exact ih _

theorem msg_wins (n : Nat) (w : GF lam) (E : GF lam → GF lam) (μ : Bits) :
    (𝓢).probMsgROM n (world w E) ((𝓢).nmaMsgGame n ((𝓢).msgForger n (signer μ))) = 1 := by
  refine probROM_of_all _ _ true fun F hF => ?_
  rw [bind_eq, fix_bind]
  refine (all_digest (P := (· = true)) F _ [] fun H _ => ?_).bind fun _ e => e
  have fns_eq {α} (p : Prog (𝓢).All α) : fixMsg F H ((𝓢).fns n p) = fix F p := lift_lift ..
  have : fixMsg F H ((𝓢).msgForger n (signer μ) ()) = fix (through F H) (signer μ ()) :=
    (lift_lift ..).trans (congrArg (Prog.lift · _) (funext fun q => by cases q <;> rfl))
  show All _ (fixMsg F H (((𝓢).msgForger n (signer μ) ()).bind _))
  rw [fixMsg, lift_bind, ← fixMsg, this]
  refine (fix_signer _ μ).bind ?_
  rintro _ ⟨r, a, rfl⟩
  show All _ (fixMsg F H ((𝓢).fns n ((𝓢).check () (toBits (H μ)) _)))
  rw [fns_eq, chWith, chainWith_through]
  exact check_true hF (toBits (H μ)) r a ▸ rfl

theorem fix_pre (F : (𝓢).Functions) (w : Vector (GF lam) 1) : All (fun p => ∃ r a, p = (F (.other (.mk 0 r)), a, #v[r, w[0]]))
    (fix F ((𝓢).others ((𝓢).pre () w))) := by
  rw [pre_eq]
  simp only [fix_bind]
  exact all_bind.2 (all_of_forall (fun r => all_bind.2 (all_of_forall (fun a => ⟨r, a, rfl⟩) _)) _)

theorem preGame_eq (A : (𝓢).PreForger) : (𝓢).preGame A =
    .query (.other .secret) fun (w : GF lam) => ((A ()).simulate ((𝓢).preOracles () #v[w]) {}).bind fun x =>
      ((𝓢).check () x.1.1 x.1.2).bind fun ok => .pure (ok && !x.2.signed.contains x.1.1) := rfl

theorem step_pre {α β : Type} {P : β → Prop} {F : (𝓢).Functions} {w : Vector (GF lam) 1} {s : PreState (𝓢)}
    {g : α × PreState (𝓢) → Prog (𝓢).All β} {K : GF lam → Prog (𝓢).PreSig α}
    (H : ∀ r a, All P (fix F (((K (F (.other (.mk 0 r)))).simulate ((𝓢).preOracles () w)
      { s with presigs := s.presigs ++ [(F (.other (.mk 0 r)), a, #v[r, w[0]])] }).bind g))) :
    All P (fix F (((Prog.query (S := (𝓢).PreSig) (.pre false) K).simulate ((𝓢).preOracles () w) s).bind g)) := by
  rw [simulate_query, bind_assoc', preOracles, bind_eq, bind_assoc', fix_bind]
  refine (fix_pre F w).bind ?_
  rintro _ ⟨r, a, rfl⟩
  exact H r a

theorem step_fin {α β : Type} {P : β → Prop} {F : (𝓢).Functions} {w : Vector (GF lam) 1} {s : PreState (𝓢)}
    {g : α × PreState (𝓢) → Prog (𝓢).All β}
    {j μ} {K : Option (Vector (GF lam) k × List (GF lam)) → Prog (𝓢).PreSig α} {pub a r x}
    (hj : s.presigs[j]? = some (pub, a, #v[r, x])) (hu : s.used.contains j = false)
    (H : All P (fix F (((K (some (a, [r + embed lam (chWith F pub a μ) * x]))).simulate ((𝓢).preOracles () w)
      { s with used := j :: s.used, signed := μ :: s.signed }).bind g))) :
    All P (fix F (((Prog.query (S := (𝓢).PreSig) (.fin j μ) K).simulate ((𝓢).preOracles () w) s).bind g)) := by
  rw [simulate_query, bind_assoc', preOracles, hj, hu]
  show All P (fix F ((((𝓢).challenge pub a μ).bind _).bind _))
  rw [bind_assoc', fix_bind, fix_challenge]
  rwa [← phi_some (k := k) (d := d) (γ := γ)] at H

theorem replay_loses (f : (𝓢).Others) (μ : Bits) : (𝓢).probROM f ((𝓢).preGame (replay μ)) = 0 := by
  refine probROM_of_all _ _ false fun F _ => ?_
  rw [preGame_eq, fix_query]
  refine step_pre fun r a => step_fin rfl rfl ?_
  show All _ (fix F (((𝓢).check () μ _).bind _))
  rw [fix_bind]
  exact all_bind.2 (all_of_forall (fun _ => by simp [fix_pure]) _)

theorem toyWins : ToyWins := fun _ _ _ _ _ w E μ =>
  ⟨probROM_of_all _ _ true fun _ hF => fix_signer_wins hF μ, fun n => msg_wins n w E μ, replay_loses _ μ⟩

theorem twoSessions_wins (w : GF lam) (E : GF lam → GF lam) (μ μ' : Bits) :
    (𝓢).probROM (world w E) (twoSessions μ μ') = 1 := by
  refine probROM_of_all _ _ true fun F hF => ?_
  show All _ (fix F ((simulate (S := (𝓢).PreSig) ((𝓢).preOracles () #v[F (.other .secret)]) _ {}).bind _))
  refine step_pre fun r₀ a₀ => step_pre fun r₁ a₁ => step_fin rfl rfl (step_fin rfl rfl ?_)
  show All _ (fix F (((𝓢).check () μ _).bind fun b => ((𝓢).check () μ' _).bind fun b' => .pure (b && b')))
  rw [fix_bind]
  refine check_true hF μ r₀ a₀ ▸ ?_
  rw [pure_bind', fix_bind]
  exact check_true hF μ' r₁ a₁ ▸ rfl

theorem preSigner_wins (w : GF lam) (E : GF lam → GF lam) (μ : Bits) :
    (𝓢).probROM (world w E) ((𝓢).preGame (preSigner μ)) = 1 := by
  refine probROM_of_all _ _ true fun F hF => ?_
  have : ∀ w s, (preSigner μ ()).simulate ((𝓢).preOracles () w) s = (signer μ ()).bind fun a => .pure (a, s) :=
    fun w s => (simulate_lift ..).trans ((simulate_forward ask _ s).trans (by rw [lift_id]))
  rw [preGame_eq, fix_query, this, bind_assoc', fix_bind]
  refine (fix_signer F μ).bind ?_
  rintro _ ⟨r, a, rfl⟩
  rw [pure_bind', fix_bind, check_true hF]; rfl

/-! ## Counts -/

theorem atMost_bind_exists {T : Sig} (hT : ∀ q, Nonempty (T.R q)) {α β} {P : T.Q → Bool} {p : Prog T α}
    {g : α → Prog T β} {n} (H : AtMost P (p.bind g) n) : ∃ x, AtMost P (g x) n := by
  induction p generalizing n with
  | pure a => exact ⟨a, H⟩
  | unif m K ih => exact ih 0 (H 0)
  | query q K ih =>
    obtain ⟨r⟩ := hT q
    obtain ⟨x, hx⟩ := ih r ((atMost_query.1 H).2 r)
    exact ⟨x, hx.mono (by split <;> omega)⟩

theorem atMost_of_lift {S : Scheme} {α} {p : Prog S.All α} {n}
    (H : AtMost PreQ.isHash (p.lift fun q => ask (S := S.PreSig) (.fn q)) n) : AtMost Query.isHash p n := by
  induction p generalizing n with
  | pure a => trivial
  | unif m K ih => exact fun i => ih i (H i)
  | query q K ih => exact atMost_query.2 ⟨(atMost_query.1 H).1, fun r => ih r ((atMost_query.1 H).2 r)⟩

theorem all_nonempty : ∀ q, Nonempty ((𝓢).All.R q)
  | .other _ => ⟨0⟩
  | .g .. => ⟨0⟩
  | .last .. => ⟨0⟩

theorem atMost_element {T : Sig} (P : T.Q → Bool) : AtMost P (element lam : Prog T _) 0 := fun _ => trivial
theorem atMost_elements {T : Sig} (P : T.Q → Bool) : AtMost P (vec (element lam : Prog T _) k) 0 :=
  atMost_vec (atMost_element P) k

theorem chain_hash (pub a js v) : AtMost Query.isHash ((𝓢).chain pub a js v) js.length := by
  induction js generalizing v with
  | nil => trivial
  | cons j js ih => exact ⟨Nat.le_add_left .., fun _ => ih _⟩

theorem chain_last (pub a js v) : AtMost Query.isLast ((𝓢).chain pub a js v) 0 := by
  induction js generalizing v with
  | nil => trivial
  | cons j js ih => exact fun _ => ih _

theorem chain_needs {β} {pub a js v} {g : Bits → Prog (𝓢).All β} {n}
    (H : AtMost Query.isHash (((𝓢).chain pub a js v).bind g) n) : ∃ v, AtMost Query.isHash (g v) (n - js.length) := by
  induction js generalizing v n with
  | nil => exact ⟨v, H⟩
  | cons j js ih =>
    obtain ⟨v, hv⟩ := ih (H.2 (0 : BitVec γ))
    exact ⟨v, hv.mono (by simp only [List.length_cons]; omega)⟩

theorem signer_hash (μ : Bits) : AtMost Query.isHash (signer μ () : Prog (𝓢).All _) (d + 1) := by
  rw [signer_eq]
  intro w
  have := (atMost_element _).bind fun r => (atMost_elements _).bind fun a => show AtMost Query.isHash
    (.query (S := (𝓢).All) (.other (.mk 0 r)) fun (pub : GF lam) =>
      ((𝓢).chain pub a (List.finRange d) (vecBits a)).bind fun v =>
        .query (.last (v ++ toBits pub.val) μ (0 : Fin 1)) fun (ch : BitVec h) =>
          .pure (μ, pub, a, r + embed lam ch * w)) ((List.finRange d).length + 1) from
    fun pub => (chain_hash ..).bind fun v => ⟨Nat.le_refl 1, fun _ => trivial⟩
  simpa using this

theorem signer_needs (μ : Bits) : ¬AtMost Query.isHash (signer μ () : Prog (𝓢).All _) d := by
  rw [signer_eq]
  intro H
  obtain ⟨r, H⟩ := atMost_bind_exists all_nonempty (H (0 : GF lam))
  obtain ⟨a, H⟩ := atMost_bind_exists all_nonempty H
  obtain ⟨v, H⟩ := chain_needs (H (0 : GF lam))
  have := H.1
  simp at this

section
variable {S : Scheme} {α β : Type} {p : Prog S.All α} {g : α → Prog S.All β} {seen : List Bits} {n : Nat}

theorem strings_bind (hp : AtMost Query.isLast p 0) (H : ∀ x, S.Strings (g x) seen n) : S.Strings (p.bind g) seen n := by
  induction p with
  | pure a => exact H a
  | unif m K ih => exact fun i => ih i (hp i)
  | query q K ih =>
    cases q with
    | other q => exact fun r => ih r (hp r)
    | g j x => exact fun r => ih r (hp r)
    | last => exact absurd hp.1 (by decide)

theorem strings_exists (hS : ∀ q, Nonempty (S.All.R q)) (hp : AtMost Query.isLast p 0)
    (H : S.Strings (p.bind g) seen n) : ∃ x, S.Strings (g x) seen n := by
  induction p with
  | pure a => exact ⟨a, H⟩
  | unif m K ih => exact ih 0 (hp 0) (H 0)
  | query q K ih =>
    obtain ⟨r⟩ := hS q
    cases q with
    | other q => exact ih r (hp r) (H r)
    | g j x => exact ih r (hp r) (H r)
    | last => exact absurd hp.1 (by decide)

end

theorem signer_strings (μ : Bits) (seen n) :
    (𝓢).Strings (signer μ ()) seen n ↔ μ ∈ seen ∨ 1 ≤ n := by
  rw [signer_eq]
  constructor
  · intro H
    obtain ⟨r, H⟩ := strings_exists all_nonempty (atMost_element _) (H (0 : GF lam))
    obtain ⟨a, H⟩ := strings_exists all_nonempty (atMost_elements _) H
    obtain ⟨v, H⟩ := strings_exists all_nonempty (chain_last ..) (H (0 : GF lam))
    by_cases e : μ ∈ seen
    · exact .inl e
    · rw [Strings, ite_eq_right e] at H; exact .inr H.1
  · refine fun H w => strings_bind (atMost_element _) fun r => strings_bind (atMost_elements _) fun a pub =>
      strings_bind (chain_last ..) fun v => ?_
    rw [Strings]
    split
    · exact fun _ => trivial
    next e => exact ⟨H.resolve_left e, fun _ => trivial⟩

theorem toyOracles : ToyOracles := by
  intro lam h k d γ w E μ μ'
  refine ⟨twoSessions_wins .., preSigner_wins .., fun _ => ⟨?_, ?_⟩, fun H => ?_, fun _ => ⟨?_, ?_⟩, fun H => ?_,
    (signer_strings ..).2 (.inr (Nat.le_refl 1)), fun H => by simpa using (signer_strings ..).1 H, ?_, fun H => ?_⟩
  · exact (signer_hash μ).lift fun q => atMost_ask (S := (scheme lam h k d γ).PreSig) (.fn q)
  · exact atMost_lift_zero (fun q => atMost_ask (S := (scheme lam h k d γ).PreSig) (.fn q)) _
  · exact signer_needs μ (atMost_of_lift (H ()).1)
  · exact fun _ y => by cases y <;> trivial
  · exact ⟨Nat.le_refl 1, fun _ y => by cases y <;> trivial⟩
  · exact absurd (H ()).2.1 (by decide)
  · rw [signIfApart, Strings, ite_eq_right (by simp)]
    refine ⟨by decide, fun y => ?_⟩
    rw [Strings, ite_eq_right (by simp)]
    refine ⟨by decide, fun y' => ?_⟩
    split
    · trivial
    · exact (signer_strings ..).2 (.inl (by simp))
  · rw [signIfApart, Strings, ite_eq_right (by simp)] at H
    have := H.2 (0 : BitVec h)
    rw [Strings, ite_eq_right (by simp)] at this
    exact absurd this.1 (by decide)

end Selection.Single
