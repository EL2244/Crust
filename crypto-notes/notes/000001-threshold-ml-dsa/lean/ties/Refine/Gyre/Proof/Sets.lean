import Refine.Gyre.Proof.Work
/-! # A set of attempts on one message

`spend` runs the completions of a set side by side. Each joint round shows the values of all attempts in a row, and after the last
one the first attempt that still runs tells its mask. The relations `First`, `Second`, `Third` and `Told` say where one attempt
stands, in terms of the calls of finish.rs. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
open _root_.Gyre.Band.Engine (atLeast)

/-! ## One attempt -/
/-- After the public test: the attempt tells the `n` values of `call`, or it has ended. -/
def Told (call : Result field.Shares) (n : ℕ) (c : Circ Fq (Option Sig)) (pass : Bool) : Prop :=
  if pass then ∃ v k, c = .ask ⟨[], v⟩ k ∧ v.length = n ∧ call ⦃ r => Holds r.val v ⦄ else c = .ret none
/-- The number of masks that open on a band. -/
def opensOf (d : finish.Doubt) : ℕ := open Classical in if h : ∃ n, finish.Doubt.opens d = ok n then h.choose.val else 0
/-- Before the opening of the band, in the wide form. -/
def Third (r : circuit.Ready) (d : finish.Doubt) (c : Circ Fq (Option Sig)) : Prop :=
  finish.Doubt.opens d ⦃ n => n.val = opensOf d ⦄ ∧ opensOf d ≤ 120 ∧
  Opens c (opensOf d) (finish.Doubt.masks d r) fun o _ c => finish.Doubt.accepts d o ⦃ Told (ok r.m) 1280 c ⦄
/-- The shares of the second opening. -/
def respond (hat : field.Shares) (r : circuit.Ready) (ch : finish.Challenge) : circuit.Form → Result field.Shares
  | .Short => finish.responses hat.deref r ch
  | .Wide => do
    let own ← finish.responses hat.deref r ch
    let own ← band.masked own.deref r.m.deref r.m2.deref
    ok ⟨own⟩
/-- What follows the second opening `o`. -/
def Tested (key : finish.Key) (r : circuit.Ready) (ch : finish.Challenge) (o : Slice U32) (c : Circ Fq (Option Sig)) :
    circuit.Form → Prop
  | .Short => finish.accepts key ch o ⦃ Told (finish.mask r) 640 c ⦄
  | .Wide => finish.Doubt.new key ch r.d.deref o ⦃ d => Third r d c ⦄
/-- Before the opening of the responses. -/
def Second (form : circuit.Form) (key : finish.Key) (hat : field.Shares) (r : circuit.Ready) (ch : finish.Challenge)
    (c : Circ Fq (Option Sig)) : Prop :=
  Opens c 2816 (respond hat r ch form) fun o _ c => Tested key r ch o c form
/-- Before the opening of the digits. -/
def First (form : circuit.Form) (key : finish.Key) (hat : field.Shares) (mu : Array U8 64#usize) (r : circuit.Ready)
    (c : Circ Fq (Option Sig)) : Prop :=
  Opens c 308 (finish.digits r) fun o _ c => finish.challenge mu r.d.deref o ⦃ ch => Second form key hat r ch c ⦄
/-- `hat` is the transform of the key share `s₁`: each prepared attempt runs the model's completion. -/
def HatIs (key : finish.Key) (hat : field.Shares) (rho : Rho) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Prop :=
  ∀ form r m mu, Prepared form r m → First form key hat mu r ((suite form).finish H (E rho) t s1 m (bytes mu.val))

theorem Opens.imp {α : Type} {c : Circ Fq α} {n call} {P Q : Slice U32 → List Fq → Circ Fq α → Prop} (h : Opens c n call P)
    (e : ∀ o w c, P o w c → Q o w c) : Opens c n call Q :=
  let ⟨v, k, h1, h2, h3, h4⟩ := h; ⟨v, k, h1, h2, h3, fun o w a b => e _ _ _ (h4 o w a b)⟩
theorem Opens.least {α : Type} {c : Circ Fq α} {n call} {P Q : Slice U32 → List Fq → Circ Fq α → Prop} (h : Opens c n call P) (j : ℕ)
    (e : ∀ o w c, P o w c → Q o w (atLeast j c)) : Opens (atLeast (j + 1) c) n call Q := by
  obtain ⟨v, k, rfl, h2, h3, h4⟩ := h
  exact ⟨v, _, rfl, h2, h3, fun o w a b => e _ _ _ (h4 o w a b)⟩
theorem Opens.told {c : Circ Fq (Option Sig)} {n call P} (h : Opens c n call P) : Told call n c true :=
  let ⟨v, k, h1, h2, h3, _⟩ := h; ⟨v, k, h1, h2, h3⟩
theorem opensOf_eq {d : finish.Doubt} {n} (e : finish.Doubt.opens d = ok n) : opensOf d = n.val := by
  have h : ∃ n, finish.Doubt.opens d = ok n := ⟨n, e⟩
  rw [opensOf, dif_pos h, (Result.ok.injEq ..).mp (h.choose_spec.symm.trans e)]
theorem transformed_hat {key rho t} {share : Slice U32} {s1 : Vec 5 Fq} (hk : KeyIs key rho t) (hs : Holds share.val (List.ofFn s1)) :
    finish.transformed key share ⦃ hat => HatIs key hat rho t s1 ⦄ := by
  obtain ⟨hat, e, h1⟩ := spec_imp_exists (finishes key rho t share s1 hk hs)
  have h2 := finishesWide key rho t share s1 hk hs
  rw [e, spec_ok] at h2 ⊢
  rintro (_ | _) r m mu hm
  · refine (h1 r m mu hm).imp fun o _ c h => spec_mono h fun ch h => h.imp fun o _ c h => spec_mono h ?_
    rintro (_ | _) h
    exacts [h, Opens.told ((if_pos rfl).mp h)]
  · refine (h2 r m mu hm).least 2 fun o _ c h => spec_mono h fun ch h => h.least 1 fun o _ c h => spec_mono h fun d h => ?_
    obtain ⟨small, -, h⟩ := spec_imp_exists h
    obtain ⟨n, en, h⟩ := spec_imp_exists h
    rw [Third, opensOf_eq en, en, spec_ok]
    cases small
    · obtain ⟨h0, rfl, hm, ha⟩ := h
      refine ⟨rfl, by omega, [], _, rfl, h0.symm, spec_mono hm fun v hv => hv ▸ holds_nil, fun o _ _ _ => spec_mono (ha o) ?_⟩
      rintro _ rfl; rfl
    · refine ⟨rfl, h.1, h.2.least 0 fun o _ c h => spec_mono h ?_⟩
      rintro (_ | _) h
      exacts [h, Opens.told ((if_pos rfl).mp h)]

/-! ## A joint round -/
/-- Attempts that each open plain values show them in a row, and each reads its stretch of the answer. -/
theorem joint_round {γ α : Type} {n : γ → ℕ} {call : γ → Result field.Shares} {P : γ → Slice U32 → List Fq → Circ Fq α → Prop}
    {xs : List γ} {cs : List (Circ Fq α)} (h : List.Forall₂ (fun a c => Opens c (n a) (call a) (P a)) xs cs) (hne : xs ≠ []) :
    ∃ vs : List (List Fq), List.Forall₂ (fun a v => v.length = n a ∧ call a ⦃ r => Holds r.val v ⦄) xs vs ∧
      vs.flatten.length = (xs.map n).sum ∧
      (∀ K j note, byShows K (together false (j + 1) cs) note =
        .show vs.flatten note fun u => byShows K (together false j (fed cs u))) ∧
      ∀ u : List Fq, u.length = (xs.map n).sum → (fed cs u).length = xs.length ∧ ∀ i a, xs[i]? = some a →
        ∃ c, (fed cs u)[i]? = some c ∧ ∀ o : Slice U32, Holds o.val ((u.drop ((xs.take i).map n).sum).take (n a)) →
          P a o ((u.drop ((xs.take i).map n).sum).take (n a)) c := by
  have parts : ∀ {xs cs}, List.Forall₂ (fun a (c : Circ Fq α) => Opens c (n a) (call a) (P a)) xs cs →
      (cs.flatMap partOf).length = (xs.map n).sum ∧ ∃ vs : List (List Fq),
        List.Forall₂ (fun a v => v.length = n a ∧ call a ⦃ r => Holds r.val v ⦄) xs vs ∧
        (cs.flatMap partOf).map (fun g => -g.2.2) = vs.flatten := by
    intro xs cs h
    induction h with
    | nil => exact ⟨rfl, [], .nil, rfl⟩
    | cons h _ ih =>
      obtain ⟨v, k, rfl, h2, h3, -⟩ := h
      obtain ⟨e, vs, h4, h5⟩ := ih
      refine ⟨by simp only [List.flatMap_cons, List.length_append, e]; simp [partOf, gatesOf, h2], v :: vs, .cons ⟨h2, h3⟩ h4, ?_⟩
      rw [List.flatMap_cons, List.map_append, h5]
      simp [partOf, gatesOf, Function.comp_def]
  obtain ⟨e, vs, h1, h2⟩ := parts h
  refine ⟨vs, h1, by rw [← h2, List.length_map, e], fun K j note => ?_, fun u hu => ⟨by rw [fed, List.length_mapIdx, h.length_eq], ?_⟩⟩
  · rw [← h2]
    simp only [together]
    split
    · rename_i hr
      obtain _ | ⟨⟨v, k, rfl, -⟩, -⟩ := h
      · exact absurd rfl hne
      · simpa using hr _ (List.mem_cons_self ..)
    · rfl
  intro i a ha
  obtain ⟨c, hc, v, k, rfl, hv, -, hP⟩ := forall₂_at h.flip ha
  have pre := (parts (List.forall₂_take i h)).1
  have hle : ((xs.take i).map n).sum + n a ≤ (xs.map n).sum := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    have := congrArg (fun l => (l.map n).sum) (List.take_append_drop i xs)
    rw [List.drop_eq_getElem_cons hi] at this
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at this
    omega
  refine ⟨_, by unfold fed; rw [List.getElem?_mapIdx, hc]; rfl, fun o ho => ?_⟩
  dsimp only
  rw [pre, show (gatesOf (⟨[], v⟩ : Round Fq)).length = n a by simp [gatesOf, hv]]
  exact hP o _ ho (by rw [List.length_take, List.length_drop]; omega)
theorem sum_const {γ : Type} (xs : List γ) (n i : ℕ) (h : i ≤ xs.length) : ((xs.take i).map fun _ => n).sum = i * n := by
  simp [min_eq_left h]

/-! ## The program of a set -/
/-- After the joint rounds, the first attempt that still runs tells its values. -/
def settleOn (A B : Plan Fq) (left : List (Circ Fq (Option Sig))) : Plan Fq :=
  match left.find? (· matches .ask ..) with
  | some (.ask last _) => .tell last.plain A
  | _ => B
theorem settle_some (A B : Plan Fq) {cs : List (Circ Fq (Option Sig))} {j : ℕ} {r k} (h : ∀ i < j, cs[i]? = some (.ret none))
    (hj : cs[j]? = some (.ask r k)) : settleOn A B cs = .tell r.plain A := by
  induction j generalizing cs with
  | zero => obtain _ | ⟨c, cs⟩ := cs <;> cases hj; rfl
  | succ j ih =>
    obtain _ | ⟨c, cs⟩ := cs
    · cases hj
    · cases h 0 (Nat.succ_pos _)
      exact ih (cs := cs) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) hj
theorem settle_none (A B : Plan Fq) {cs : List (Circ Fq (Option Sig))} (h : ∀ i < cs.length, cs[i]? = some (.ret none)) :
    settleOn A B cs = B := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h 0 (Nat.succ_pos _)
    exact ih fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
variable (Γ : Suite) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w n : ℕ)
theorem spend_nil (m : Option Bytes) : spend Γ H pk t s1 w n m [] = .stop := by cases n <;> cases m <;> rfl
theorem spend_ask {ms : List (Γ.Ready Fq)} (h : ms ≠ []) :
    spend Γ H pk t s1 w (n + 1) none ms = .ask fun m => .echo (spend Γ H pk t s1 w n (some m) ms) := by
  obtain _ | _ := ms
  exacts [absurd rfl h, rfl]
theorem spend_set (m : Bytes) {ms : List (Γ.Ready Fq)} (h : ms ≠ []) : spend Γ H pk t s1 w (n + 1) (some m) ms =
    byShows (settleOn (spend Γ H pk t s1 w n none (ms.drop (w + 1))) (spend Γ H pk t s1 w n (some m) (ms.drop (w + 1))))
      (together false Γ.joint ((ms.take (w + 1)).map (Γ.finish H pk.A t s1 · (take 64 (H (take 64 (H pk.encode) ++ m))))))
      ((ms.take (w + 1)).map fun r => (Γ.pub r, m)) := by
  obtain _ | _ := ms
  · exact absurd rfl h
  rw [spend]
  congr 1
  funext left
  induction left with
  | nil => rfl
  | cons c cs ih => cases c; exacts [ih, rfl]
theorem shows_done {α : Type} (K : List (Circ Fq α) → Plan Fq) (cs : List (Circ Fq α)) (note) :
    byShows K (together false 0 cs) note = K cs := rfl
theorem joint_short : (suite .Short).joint = 2 := rfl
theorem joint_wide : (suite .Wide).joint = 3 := rfl
/-- The attempts of a set stand before their first opening. -/
theorem set_first {key hat rho form} (h : HatIs key hat rho t s1) {rs ms} (hr : List.Forall₂ (Prepared form) rs ms) (mu : Array U8 64#usize) :
    List.Forall₂ (First form key hat mu) rs (ms.map ((suite form).finish H (E rho) t s1 · (bytes mu.val))) :=
  List.forall₂_map_right_iff.2 (hr.imp fun _ _ hm => h form _ _ mu hm)
/-- `μ` of a formatted message. -/
theorem mu_is {key rho} (hk : KeyIs key rho t) (m : Slice U8) : mldsa.hash.mu_internal key.stock.tr m ⦃ mu =>
    bytes mu.val = take 64 (H (take 64 (H (PK.of (rho, E rho) t).encode) ++ bytes m.val)) ⦄ := by
  refine spec_mono (Mldsa.mu_internal_spec _ _) fun mu e => ?_
  rw [e, Fips204.take_out _ (by norm_num), Fips204.take_out _ (by norm_num), ← hk.encoded, hk.stock.2.2.2.2]
end Refine.Gyre
