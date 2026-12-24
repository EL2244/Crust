import Refine.Nunatak.Statement.KeygenBind
import Refine.Nunatak.Proof.Keygen.Top
import Refine.Nunatak.Proof.Keygen.Imported
import Refine.Nunatak.Proof.Keygen.Bind.Listed
/-! # Three honest parties on the public calls take the steps of advance -/
noncomputable section
namespace Refine.Nunatak.Keygen.Drive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Honest
open nunatak (Abort)

abbrev Buf := alloc.vec.Vec U8
abbrev Node := nunatak.keygen.Keygen
theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = ok b) :
    ∃ a, x = ok a ∧ f a = ok b := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => rw [bind_tc_vis] at h; have := congrArg Result.match h; simp at this
  | div => rw [bind_tc_div] at h; have := congrArg Result.match h; simp at this
theorem of_spec {α : Type} {x : Result α} {P : α → Prop} {a} (e : x = ok a) (h : x ⦃ P ⦄) : P a := by
  obtain ⟨b, e', hb⟩ := spec_imp_exists h
  cases Result.ok_injective (e.symm.trans e'); exact hb
theorem each {α β γ : Type} {a : Party → α} {y : Party → β} {f : α → Result (core.result.Result β Abort)}
    (h : ∀ p, f (a p) = ok (.Ok (y p))) (rest : List β → Result (Option γ)) : eachThen (.ofFn a) f rest = rest (.ofFn y) := by
  simp only [eachThen, ofFn3, List.mapM_cons, List.mapM_nil, h, bind_tc_ok, pure, allOk, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]
variable [nunatak.Ext]
theorem by_succ (step job L n xs ins) : togetherBy step job L (n + 1) xs ins =
    eachThen (xs.zip ins) (fun y => step y.1 (alloc.vec.Vec.deref y.2)) fun ys =>
      relayThen job (L - n) (ys.map (·.2)) (togetherBy step job L n (ys.map (·.1))) := by
  rw [togetherBy]
  unfold eachThen relayThen
  refine congrArg _ (funext fun rs => ?_)
  cases allOk rs <;> rfl
theorem round_eq {x : Node} (h₁ : x.step.val ≠ 1) (h₂ : x.step.val ≠ 2) (z) :
    nunatak.keygen.Keygen.round x z = nunatak.keygen.Keygen.advance x z := by
  unfold nunatak.keygen.Keygen.round
  rw [if_neg fun e => h₁ (by rw [e]; rfl), if_neg fun e => h₂ (by rw [e]; rfl)]
theorem bind_state {x : Node} {keys z y} (e : nunatak.keygen.Keygen.bind x keys z = ok (.Ok y)) :
    ∃ c, nunatak.keygen.Keygen.advance x z = ok (.Ok (y.1.state, c)) := by
  unfold nunatak.keygen.Keygen.bind at e
  split at e
  · cases Result.ok_injective e
  obtain ⟨d, -, e⟩ := of_bind e
  split at e
  swap
  · cases Result.ok_injective e
  obtain ⟨r, er, e⟩ := of_bind e
  cases r with
  | Err a => simp only [branch_err, residual_err, bind_tc_ok] at e; cases Result.ok_injective e
  | Ok v =>
    obtain ⟨s, c⟩ := v
    simp only [branch_ok, bind_tc_ok] at e
    obtain ⟨_, -, e⟩ := of_bind e
    obtain ⟨_, -, e⟩ := of_bind e
    obtain ⟨_, -, e⟩ := of_bind e
    obtain ⟨_, -, e⟩ := of_bind e
    cases Result.ok_injective e
    exact ⟨c, er⟩
omit [nunatak.Ext] in
theorem head_spec : nunatak.keygen.HEAD ⦃ n => n.val = 85 ⦄ := by
  unfold nunatak.keygen.HEAD
  have : nunatak.keygen.RUN.val = 64 := by unfold nunatak.keygen.RUN; rfl
  step as ⟨n, hn⟩
  scalar_tac
theorem checked_input {y : nunatak.keygen.Bound} {f s : Slice U8} {z} (e : nunatak.keygen.Bound.checked y f s = ok (.Ok z))
    (lf : 85 ≤ f.val.length ∧ f.val.length < 2 ^ 30) (ls : 85 ≤ s.val.length ∧ s.val.length < 2 ^ 30) :
    ∃ input : Slice U8, input.val = 2#u8 :: (f.val.drop 85 ++ s.val.drop 85) ∧
      nunatak.keygen.Keygen.advance y.state input = ok (.Ok z) := by
  have big := usize_big
  unfold nunatak.keygen.Bound.checked at e
  obtain ⟨⟨lo, hi⟩, -, e⟩ := of_bind e
  obtain ⟨r, -, e⟩ := of_bind e
  cases r with
  | Err a => simp only [branch_err, residual_err, bind_tc_ok] at e; cases Result.ok_injective e
  | Ok _ =>
  simp only [branch_ok, bind_tc_ok] at e
  obtain ⟨r, -, e⟩ := of_bind e
  cases r with
  | Err a => simp only [branch_err, residual_err, bind_tc_ok] at e; cases Result.ok_injective e
  | Ok _ =>
  simp only [branch_ok, bind_tc_ok] at e
  obtain ⟨v₀, e₀, e⟩ := of_bind e
  obtain ⟨i, ei, e⟩ := of_bind e
  obtain ⟨a, ea, e⟩ := of_bind e
  obtain ⟨v₁, e₁, e⟩ := of_bind e
  obtain ⟨j, ej, e⟩ := of_bind e
  obtain ⟨b, eb, e⟩ := of_bind e
  obtain ⟨v₂, e₂, e⟩ := of_bind e
  have hi := of_spec ei head_spec
  have hj := of_spec ej head_spec
  have h₀ : v₀.val = [2#u8] := by simpa using of_spec e₀ (alloc.vec.Vec.push_spec _ _ (by simp; omega))
  have ha := (of_spec ea (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ f (by simp [Slice.length]; omega))).1
  have hb := (of_spec eb (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨j⟩ s (by simp [Slice.length]; omega))).1
  simp only [hi, hj] at ha hb
  have h₁ := of_spec e₁ (extend_spec _ _ (by rw [h₀, ha]; simp; omega))
  have h₂ := of_spec e₂ (extend_spec _ _ (by rw [h₁, h₀, ha, hb]; simp; omega))
  exact ⟨_, by rw [deref_val, h₂, h₁, h₀, ha, hb]; simp, e⟩

/-- An honest run of a job: the claims on the calls, and the states I r p, inputs and replies of party p at stage r. -/
structure Plan (H : Hashes) (job : nunatak.keygen.Job) (last : ℕ) (keys : Party → Bytes) (At : Party → Node → State H → Prop)
    (step : Party → Node → State H → Bytes → Except Abort (Outbox field (kem H) × State H)) (b : State H → ℕ)
    (length : ℕ → Party → Party → ℕ) (I : ℕ → Party → State H → Prop) (input reply : ℕ → Party → Bytes) : Prop where
  calls : ∀ p, BindCalls H (At p) (step p) last b
  advance : ∀ p x st z, At p x st → st.stage < last → nunatak.keygen.Keygen.advance x z ⦃ r =>
    Gives r (step p x st (bytes z.val)) fun y o => At p y.1 o.2 ∧ bytes y.2.val = sealed H o.2 st.stage o.1 ⦄
  place : ∀ p x st, At p x st → x.step.val = st.stage
  relay : ∀ (r : Usize) replies, nunatak.keygen.relay job r replies ⦃ y =>
    Gives y (relayWith length last r.val (replies.val.map fun v => bytes v.val)) fun a b => a.val.map (fun v => bytes v.val) = b ⦄
  stage : ∀ r ≤ last, ∀ p st, I r p st → st.stage = r ∧ st.me = p
  step : ∀ r < last, ∀ p x st, I r p st → ∃ o, step p x st (input r p) = .ok o ∧ I (r + 1) p o.2 ∧ sealed H o.2 r o.1 = reply r p
  relayed : ∀ r < last, relayWith length last r (.ofFn (reply r)) = .ok (.ofFn (input (r + 1)))
  digest : ∃ d, ∀ p st st', I 1 p st → I 2 p st' → digestOf H (b st) keys st' = d
  two : ∀ p, (reply 1 p).length = p.val * 1568 ∧ input 2 p = 2 :: (reply 1 (lower p) ++ reply 1 (higher p))
  zero : ∀ p, input 0 p = []
  small : last ≤ 9
variable {H : Hashes} {job last keys At step b length I input reply}
  (P : Plan H job last keys At step b length I input reply)
variable (At I) in
def Now (r : ℕ) (x : Party → Node) : Prop := ∀ p, ∃ st : State H, At p (x p) st ∧ I r p st
include P
theorem Plan.one {r x} {z : Party → Slice U8} (hr : r < last) (h : Now At I r x) (e : ∀ p, bytes (z p).val = input r p) :
    ∃ y : Party → Node × Buf, (∀ p, nunatak.keygen.Keygen.advance (x p) (z p) = ok (.Ok (y p))) ∧
      Now At I (r + 1) (fun p => (y p).1) ∧ ∀ p, bytes (y p).2.val = reply r p := by
  have one (p : Party) : ∃ y, nunatak.keygen.Keygen.advance (x p) (z p) = ok (.Ok y) ∧
      (∃ st, At p y.1 st ∧ I (r + 1) p st) ∧ bytes y.2.val = reply r p := by
    obtain ⟨st, a, i⟩ := h p
    have s := (P.stage r hr.le p st i).1
    obtain ⟨o, eo, io, so⟩ := P.step r hr p (x p) st i
    obtain ⟨_, er, g⟩ := spec_imp_exists (P.advance p _ st (z p) a (by omega))
    rw [e, eo] at g
    obtain ⟨y, rfl, g₁, g₂⟩ := Gives.ok g
    exact ⟨y, er, ⟨o.2, g₁, io⟩, by rw [g₂, s, so]⟩
  choose y ey hy using one
  exact ⟨y, ey, fun p => (hy p).1, fun p => (hy p).2⟩
theorem Plan.hand {r} {v : Party → Buf} (hr : r < last) (e : ∀ p, bytes (v p).val = reply r p) :
    ∃ nx : Party → Buf, (∀ p, bytes (nx p).val = input (r + 1) p) ∧
      ∀ rest : List Buf → Result (Option (List nunatak.keygen.Share)), relayThen job r (.ofFn v) rest = rest (.ofFn nx) := by
  have big := usize_big
  have small := P.small
  have len : ([v 0, v 1, v 2] : List Buf).length ≤ Usize.max := by simp; omega
  obtain ⟨y, er, g⟩ := spec_imp_exists (P.relay ⟨BitVec.ofNat _ r⟩ (alloc.vec.Vec.deref (.from _ len)))
  have m : ((alloc.vec.Vec.deref (alloc.vec.Vec.from _ len)).val.map fun v => bytes v.val) = .ofFn (reply r) := by
    rw [deref_val']
    show [bytes (v 0).val, bytes (v 1).val, bytes (v 2).val] = _
    rw [e, e, e]; rfl
  rw [usize_mk_val r (by omega), m, P.relayed r hr] at g
  obtain ⟨nx, rfl, g'⟩ := Gives.ok g
  replace g : nx.val.map (fun v => bytes v.val) = .ofFn (input (r + 1)) := g'
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (show nx.val.length = 3 by simpa using congrArg List.length g)
  rw [e, ofFn3] at g
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at g
  refine ⟨![a, b, c], fun p => by fin_cases p; exacts [g.1, g.2.1, g.2.2], fun rest => ?_⟩
  rw [relayThen, ofFn3, vecOf, dif_pos len, bind_tc_ok, er, bind_tc_ok]
  exact congrArg rest e
/-- From stage 3 on, round is advance. -/
theorem Plan.late (n : ℕ) (hn : n + 3 ≤ last) (x : Party → Node) (ins : Party → Buf) (h : Now At I (last - n) x)
    (e : ∀ p, bytes (ins p).val = input (last - n) p) :
    togetherBy nunatak.keygen.Keygen.round job (last - 1) n (.ofFn x) (.ofFn ins) =
      togetherBy nunatak.keygen.Keygen.advance job (last - 1) n (.ofFn x) (.ofFn ins) := by
  induction n generalizing x ins with
  | zero => rw [togetherBy, togetherBy]
  | succ n ih =>
    obtain ⟨y, ey, now, by₂⟩ := P.one (z := fun p => alloc.vec.Vec.deref (ins p)) (by omega) h fun p => by rw [deref_val', e]
    obtain ⟨nx, bn, en⟩ := P.hand (v := fun p => (y p).2) (by omega) by₂
    have er (p) : nunatak.keygen.Keygen.round (x p) (alloc.vec.Vec.deref (ins p)) = ok (.Ok (y p)) := by
      obtain ⟨st, a, i⟩ := h p
      have := (P.place p _ st a).trans (P.stage _ (by omega) p st i).1
      rw [round_eq (by omega) (by omega), ey]
    have k : last - (n + 1) + 1 = last - n := by omega
    rw [k] at now bn
    rw [by_succ, by_succ, show (List.ofFn x).zip (List.ofFn ins) = List.ofFn fun p => (x p, ins p) from rfl,
      each (y := y) er, each (y := y) ey, show last - 1 - n = last - (n + 1) by omega]
    exact (en _).trans ((ih (by omega) _ nx now bn).trans (en _).symm)
theorem Plan.drives (three : 3 ≤ last) {ks} (k : identityKeys ks = keys) (D : Distinct keys) (short : ∀ p, (keys p).length < 2 ^ 30)
    (x : Party → Node) (h : Now At I 0 x) : inPublic job (last - 1) ks (.ofFn x) =
      togetherBy nunatak.keygen.Keygen.advance job (last - 1) last (.ofFn x) (List.replicate 3 (alloc.vec.Vec.new U8)) := by
  subst k
  obtain ⟨d, hd⟩ := P.digest
  obtain ⟨y₀, e₀, n₁, b₀⟩ := P.one (z := fun _ => alloc.vec.Vec.deref (alloc.vec.Vec.new U8)) (by omega) h
    fun p => by rw [P.zero]; rfl
  obtain ⟨i₁, c₁, r₁⟩ := P.hand (v := fun p => (y₀ p).2) (by omega) b₀
  obtain ⟨y₁, e₁, n₂, b₁⟩ := P.one (z := fun p => alloc.vec.Vec.deref (i₁ p)) (by omega) n₁ fun p => by rw [deref_val', c₁]
  obtain ⟨i₂, c₂, r₂⟩ := P.hand (v := fun p => (y₁ p).2) (by omega) b₁
  obtain ⟨y₂, e₂, n₃, b₂⟩ := P.one (z := fun p => alloc.vec.Vec.deref (i₂ p)) (by omega) n₂ fun p => by rw [deref_val', c₂]
  obtain ⟨i₃, c₃, r₃⟩ := P.hand (v := fun p => (y₂ p).2) (by omega) b₂
  have f₀ (p) : nunatak.keygen.Keygen.round (x p) (alloc.vec.Vec.deref (alloc.vec.Vec.new U8)) = ok (.Ok (y₀ p)) := by
    obtain ⟨st, a, i⟩ := h p
    have := (P.place p _ st a).trans (P.stage _ (by omega) p st i).1
    rw [round_eq (by omega) (by omega), e₀]
  have f₁ (p) : ∃ w, nunatak.keygen.Keygen.bind (y₀ p).1 ks (alloc.vec.Vec.deref (i₁ p)) = ok (.Ok w) ∧ w.1.state = (y₁ p).1 ∧
      bytes w.1.digest.val = d ∧ bytes w.2.val = headOf p d ++ reply 1 p := by
    obtain ⟨st, a, i⟩ := n₁ p
    obtain ⟨s, me⟩ := P.stage _ (by omega) p st i
    obtain ⟨o, eo, io, so⟩ := P.step 1 (by omega) p (y₀ p).1 st i
    obtain ⟨_, er, g⟩ := spec_imp_exists ((P.calls p).bind _ st ks (alloc.vec.Vec.deref (i₁ p)) a short)
    rw [if_neg (not_not.2 s), if_neg (not_not.2 D), deref_val', c₁, eo] at g
    obtain ⟨w, rfl, -, -, g₁, g₂⟩ := Gives.ok g
    obtain ⟨c, ec⟩ := bind_state er
    have g₁ := g₁.trans (hd p st _ i io)
    refine ⟨w, er, ?_, g₁, by rw [g₂, g₁, me, so]⟩
    have := Result.ok_injective (ec.symm.trans (e₁ p))
    exact congrArg Prod.fst (core.result.Result.Ok.inj this)
  choose w g₁ s₁ d₁ o₁ using f₁
  have dl : d.length = 64 := by rw [← d₁ 0]; simp
  have hl (p) : (headOf p d).length = 85 := by simp [headOf, ascii, dl]
  have wl (p) : (w p).2.val.length = 85 + p.val * 1568 := by
    have := congrArg List.length (o₁ p)
    rw [List.length_append, hl, (P.two p).1] at this
    simpa using this
  have pass (p) : named p (p.val * 1568) d (bytes (w p).2.val) = .ok () := by
    rw [named, if_neg (by simp [wl]), if_pos (by rw [o₁, List.take_left' (hl p)])]
  have f₂ (p) : nunatak.keygen.Bound.checked (w p).1 (alloc.vec.Vec.deref (w (lower p)).2) (alloc.vec.Vec.deref (w (higher p)).2) =
      ok (.Ok (y₂ p)) := by
    obtain ⟨st, a, i⟩ := n₂ p
    obtain ⟨s, me⟩ := P.stage _ (by omega) p st i
    obtain ⟨o, eo, -⟩ := P.step 2 (by omega) p (w p).1.state st i
    have u : unbound p d (bytes (w (lower p)).2.val) (bytes (w (higher p)).2.val) = .ok (input 2 p) := by
      rw [unbound, pass, pass, o₁, o₁, List.drop_left' (hl _), List.drop_left' (hl _), (P.two p).2]
      rfl
    obtain ⟨_, er, g⟩ := spec_imp_exists ((P.calls p).checked (w p).1 st (alloc.vec.Vec.deref (w (lower p)).2)
      (alloc.vec.Vec.deref (w (higher p)).2) (by rw [s₁]; exact a) s)
    rw [me, d₁, deref_val', deref_val', u, Import.ok_bind, eo] at g
    obtain ⟨z, rfl, -⟩ := Gives.ok g
    have lt (q : Party) : q.val * 1568 < 5000 := by omega
    obtain ⟨t, ht, et⟩ := checked_input er (by rw [deref_val', wl]; have := lt (lower p); omega)
      (by rw [deref_val', wl]; have := lt (higher p); omega)
    have : t = alloc.vec.Vec.deref (i₂ p) := by
      apply Slice.ext; apply bytes_injective
      rw [ht, deref_val', deref_val', deref_val', c₂, (P.two p).2, ← List.drop_left' (l₂ := reply 1 (lower p)) (hl (lower p)),
        ← List.drop_left' (l₂ := reply 1 (higher p)) (hl (higher p)), ← o₁, ← o₁]
      simp [bytes, byte]
    rw [er, ← et, this, s₁, e₂]
  obtain ⟨m, rfl⟩ : ∃ m, last = m + 3 := ⟨last - 3, by omega⟩
  have late := P.late m le_rfl (fun p => (y₂ p).1) i₃ (by rwa [show m + 3 - m = 3 by omega]) (by rwa [show m + 3 - m = 3 by omega])
  rw [show m + 3 - 1 = m + 2 from rfl] at late ⊢
  have left : inPublic job (m + 2) ks (.ofFn x) =
      togetherBy nunatak.keygen.Keygen.round job (m + 2) m (.ofFn fun p => (y₂ p).1) (.ofFn i₃) := by
    unfold inPublic
    rw [each (y := fun p => ((⟨(y₀ p).1, ks⟩ : nunatak.keygen.Listed), (y₀ p).2)) fun p => listed_round ⟨x p, ks⟩ _ _ (f₀ p)]
    refine (r₁ _).trans ?_
    refine (each (a := fun p => ((⟨(y₀ p).1, ks⟩ : nunatak.keygen.Listed), i₁ p)) (y := w) g₁ _).trans ?_
    refine (each (a := fun p => ((w p).1, p)) (y := y₂) (fun p => ?_) _).trans (r₃ _)
    rw [← f₂]
    fin_cases p <;> rfl
  rw [left, late, by_succ]
  refine Eq.symm ((each (a := fun p => (x p, alloc.vec.Vec.new U8)) (y := y₀) e₀ _).trans ?_)
  rw [Nat.sub_self]
  refine (r₁ _).trans ?_
  rw [by_succ]
  refine (each (a := fun p => ((y₀ p).1, i₁ p)) (y := y₁) e₁ _).trans ?_
  rw [show m + 2 - (m + 1) = 1 by omega]
  refine (r₂ _).trans ?_
  rw [by_succ]
  refine (each (a := fun p => ((y₁ p).1, i₂ p)) (y := y₂) e₂ _).trans ?_
  rw [show m + 2 - m = 2 by omega]
  exact r₃ _
omit P

omit [nunatak.Ext] in
theorem two_wire {wire : ℕ → Party → Party → Bytes} (len : ∀ i j, (wire 1 i j).length = if i = j then 0 else i.val * 1568)
    (one : ∀ i j, i ≠ j → wire 1 i j = wire 1 i (i + 1)) (p : Party) : (replyOf wire 1 p).length = p.val * 1568 ∧
      inputOf wire 2 p = 2 :: (replyOf wire 1 (lower p) ++ replyOf wire 1 (higher p)) := by
  have self (i) : wire 1 i i = [] := List.length_eq_zero_iff.1 (by simpa using len i i)
  refine ⟨(len p (p + 1)).trans (if_neg (Session.near p).1.symm), ?_⟩
  show _ :: _ = _ :: (wire 1 _ (_ + 1) ++ wire 1 _ (_ + 1))
  rw [flat3, ← one (lower p) p (by revert p; decide), ← one (higher p) p (by revert p; decide)]
  fin_cases p <;> simp [lower, higher, self]
variable (R : Runs H) {own : Party → Bytes} (kem : KemAgrees H own) (fresh : Party → Str32) (keys)
include R kem
theorem plan_generate {roles ρ} (hr : IsRoles roles ρ)
    (G : ∀ own, BindCalls H (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles) :
    Plan H (.Generate roles) 9 keys (fun p => Holds H (own p)) (fun p x st => next H (own p) st (early H x st))
      (fun st => roleByte st.roles) (messageLength ρ) (Honest.At H own ρ fresh) (inputOf (wire H own ρ fresh))
      (replyOf (wire H own ρ fresh)) := by
  have C := calls R
  have W := course (ρ := ρ) (fresh := fresh) (agree R kem) (reads H) (takes R kem fresh)
  refine ⟨fun p => G (own p), fun p x st z a l => ?_, fun _ _ _ a => a.place.2.1, fun r v => C.relay roles ρ r v hr,
    fun r _ p st i => ⟨i.facts.2.2, i.facts.1⟩, fun r l p x st i => ?_, W.relay,
    ⟨H.sha (runInput (roleByte ρ) keys fun j => helloBytes H (Honest.helloOf H own fresh j)), fun p st st' i i' => ?_⟩,
    two_wire (fun i j => ?_) fun i j d => ?_, fun _ => rfl, le_rfl⟩
  · have := C.advance (own p) x st z a
    rwa [if_neg l.ne] at this
  · obtain ⟨o, a, b, c⟩ := W.step r l.le p st (early H x st) i
    exact ⟨o, a, b, c l⟩
  · rw [i.facts.2.1, show st' = _ from i']; rfl
  · exact (wire_length (agree R kem) (reads H) (by omega) i j).trans (by simp [messageLength, bodyLength])
  · have two : 1 < 2 := by omega
    unfold wire; rw [(sent_early two d.symm).1]; simp only [two, if_true]
theorem plan_import {K : Dealing} (sum : tOf (expandA K.rho) (∑ p, K.piece p) = K.t)
    (J : ∀ own, BindCalls H (HoldsImport H own K) (fun _ st => importNext H own K st) 4 fun _ => 0) :
    Plan H .Import 4 keys (fun p => HoldsImport H (own p) K) (fun p _ st => importNext H (own p) K st) (fun _ => 0) importLength
      (fun r p st => st = Import.state H own K fresh r p) (inputOf (Import.wire H own K fresh))
      (replyOf (Import.wire H own K fresh)) := by
  have C := imports R
  have W := Import.course (K := K) (fresh := fresh) (agree R kem) (takes R kem fresh) sum
  refine ⟨fun p => J (own p), fun p x st z a l => ?_, fun _ _ _ a => a.place.2.2.1, C.relay,
    fun r l p st i => i ▸ ⟨W.stage r l p, Import.state_me r p⟩, fun r l p x st i => ?_, W.relay,
    ⟨H.sha (runInput 0 keys fun j => helloBytes H (Honest.helloOf H own fresh j)), fun p st st' i i' => ?_⟩,
    two_wire (fun i j => ?_) fun i j d => ?_, fun _ => rfl, by omega⟩
  · have := C.advance (own p) K x st z a
    rwa [if_neg l.ne] at this
  · obtain ⟨o, a, b⟩ := W.step r l.le p
    exact ⟨_, i ▸ a, rfl, b l⟩
  · rw [i']; rfl
  · exact (Import.wire_length (by omega) i j).trans (by simp [importLength])
  · simp [Import.wire, Import.sent, toAll, d.symm, (Session.near i).1]
omit kem in
theorem drives_of
    (G : ∀ own, BindCalls H (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
    (J : ∀ own K, BindCalls H (HoldsImport H own K) (fun _ st => importNext H own K st) 4 fun _ => 0) : Drives H :=
  fun _ x fresh _ D short kem =>
    ⟨fun _ _ hr hx => (plan_generate _ R kem fresh hr G).drives (by omega) rfl D short x fun p => ⟨_, hx p, rfl⟩,
      fun K sum hx => (plan_import _ R kem fresh sum (J · K)).drives (by omega) rfl D short x fun p => ⟨_, hx p, rfl⟩⟩

end Refine.Nunatak.Keygen.Drive
