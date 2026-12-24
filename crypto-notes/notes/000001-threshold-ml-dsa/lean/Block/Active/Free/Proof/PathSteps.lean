import Block.Active.Bought.Proof.Top
import Block.Active.Free.Witness
/-! # The steps of party 0 after a command under the label `2^80` -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought.Freed
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.all false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {β : Type} {j n old : ℕ} {p : Place} {h : T.suite.Hist}
def Low (n : ℕ) : Prop := n ≠ 1 ∧ n ≤ 4
instance : Decidable (Low n) := inferInstanceAs (Decidable (_ ∧ _))
/-- The log, where the command `cmd 1` ran under the label `2^80`. -/
structure Told (cmd : ℕ → Command τ) (w : Log (Wired T)) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = (· = 2)
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ n ≠ 1 ∧ t = cmd n ∨ i = 0 ∧ n = 2 ^ 80 ∧ t = cmd 1
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
structure At (cmd : ℕ → Command τ) (u : Rest T) (c : Cfg T) (k : ℕ → ℕ) (notes) (m : ℕ → Machine) (l : ℕ → T.suite.Local) (b : Prep) : Prop where
  told : Told cmd c.log k notes
  state : ∀ i, (c.state i).1.1 = m i ∧ (c.state i).2 = l i ∧ ∀ n < k i, n ≠ 1 → n ∈ (c.state i).1.2
  shared : c.shared.1 = (u.1, (b, u.2.1), u.2.2)
  tame : Tame c.shared.2.1
section
variable {c : Cfg T} {cmd : ℕ → Command τ} {u : Rest T} {k : ℕ → ℕ} {notes : List (ℕ × ℕ × Note τ)} {m : ℕ → Machine} {l : ℕ → T.suite.Local} {b : Prep}
theorem can_hash (A : At cmd u c k notes m l b) (a j r) :
    Gets σ (.mk (resource (.inr (.G a j r)))) c fun y c' => y = (default, 0) ∧ At cmd u c' k notes m l b := by
  obtain ⟨N, t, o⟩ := hash_goes (σ := σ) none a j r A.tame
  refine (can_resource (r := (default, 0)) (z' := (c.shared.1, N, ())) ?_).mono fun _ _ ⟨e, e'⟩ => ⟨_, e, rfl, e' ▸ ⟨A.told, A.state, A.shared, t⟩⟩
  rw [A.told.corrupt]; exact o.map fun r => (r.1, c.shared.1, r.2)
theorem can_go {i n x} (hn : Low n) (hi : i ≠ 2) {e : T.suite.Proof} {ok l₁ o nt m' b' acts ms l₂} (A : At cmd u c k notes m l b) (one : One cmd)
    (hx : x = .inl (cmd n) ∧ n = k i ∧ e = .none ∨ x.isRight ∧ n < k i) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (h₁ : Cx σ i (hear i (l i) e) (ok, l₁)) (h₂ : Runs σ.tab i ok e ((m i).step i n x) b [] (((o, nt), m'), b', acts))
    (h₃ : Cx σ i (emitAll (emit i n e) acts l₁) (ms, l₂)) : Gets σ (go i n x e) c fun r c' => r = (o, ms) ∧
      c'.log = c.log.add (.step i n (x.map id (·, e)) (o, ms) nt) ∧
      At cmd u c' (bump k i x) (nt.map (i, n, ·) ++ notes) (update m i m') (update l i l₂) b' := by
  obtain ⟨w, st, z, N, ⟨⟩⟩ := c
  obtain ⟨W, S, rfl, t⟩ := A
  have ok' : ¬ w.Corrupt i ∧ (rulesOf T).allows w i n (x.map id (·, e)) ∧ ((x.map id (·, e)).isLeft → ∀ t, ¬ w.Started i n t) := by
    refine ⟨W.corrupt ▸ hi, ?_, fun q t s => ?_⟩
    · refine (Set.encard_le_encard fun y hy => ?_).trans (Set.encard_le_one_iff_subsingleton.2 one)
      obtain ⟨h', S, msg, hy | ⟨j, n', q⟩⟩ := hy
      · rcases hx with ⟨rfl, -⟩ | ⟨q, -⟩
        exacts [⟨_, _, _, _, Sum.inl.inj hy⟩, by cases x <;> cases q; cases hy]
      · exact ((W.started ..).1 (plain_started.1 q)).elim (fun q => ⟨_, _, _, _, q.2.2.symm⟩) fun q => ⟨_, _, _, _, q.2.2.symm⟩
    · rcases hx with ⟨-, q', -⟩ | ⟨q', -⟩
      · rcases (W.started ..).1 s with s | s
        · have := s.1; omega
        · have := s.2.1; have := hn.2; omega
      · cases x
        exacts [(nomatch q'), nomatch q]
  have e₁ : (x.map id (·, e)).elim (fun _ => .none) (·.2) = e := by
    rcases hx with ⟨rfl, -, q⟩ | ⟨q, -⟩
    exacts [q.symm, by cases x <;> cases q; rfl]
  have e₂ : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  have es : st i = ((m i, (st i).1.2), l i) := Prod.ext (Prod.ext (S i).1 rfl) (S i).2.1
  obtain ⟨N₁, t₁, o₁⟩ := code_on hi h₁ (u.1, (b, u.2.1), u.2.2) t
  obtain ⟨N₂, t₂, o₂⟩ := code_on hi h₃ (u.1, (b', u.2.1), u.2.2) t₁
  have run : Goes σ (((Wired T).step i n (x.map id (·, e)) () (st i)).serve ((Wired T).link bad i) ((u.1, (b, u.2.1), u.2.2), N, ()))
      ((((o, ms), nt), (m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), N₂, ()) := by
    rw [es]
    simp only [e₁, e₂]
    erw [serve_seq]
    refine Walk.bind o₁ ?_
    erw [serve_seq]
    refine Goes.bind (a := (((((o, nt), m', insert n (st i).1.2), acts), (u.1, (b', u.2.1), u.2.2), N₁, ()))) ?_ ?_
    · show Goes σ (Prog.serve _ (Prog.serve _ ((P₃ T).step i n x () (m i, (st i).1.2)) _) _) _
      refine step_on (r := (((o, nt), m'), b', acts)) hi (fun q => ?_) u.1 u.2.2 (N₁, ()) ho h₂
      rcases hx with ⟨rfl, -⟩ | ⟨-, q'⟩
      exacts [(nomatch q), (S i).2.2 _ q' hn.1]
    erw [serve_seq]
    exact Walk.bind o₂ (.ret _ _)
  refine ⟨some (o, ms), ⟨w.add (.step i n (x.map id (·, e)) (o, ms) nt), update st i ((m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), N₂, ()⟩,
    ?_, _, rfl, rfl, rfl, ⟨?_, fun j n' t => ?_, fun j n' y => ?_⟩, fun j => ?_, rfl, t₂⟩
  · rw [go, OptionT.run_mk, serve_map, serve_call]
    refine Walk.map (a := (some ((o, ms), nt), _)) _ ?_
    show Goes σ (((rulesOf T).answer (.step i n (x.map id (·, e))) _).bind fun r => .ret (r.1, r.2)) _
    rw [Model.answer, if_pos ok']
    refine Goes.bind (a := (some ((o, ms), nt), _)) (Goes.bind (a := ()) (.draw () (mem_pure _) (.ret _ _)) ?_) (.ret _ _)
    dsimp only
    rw [W.corrupt]
    exact Walk.bind run (by convert Walk.pure _ _)
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans W.corrupt
  · have := W.started j n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    rcases hx with ⟨rfl, rfl, -⟩ | ⟨q, q'⟩
    · simp only [show bump k i (.inl (cmd (k i))) = update k i (k i + 1) from if_pos rfl, Sum.map_inl, id, Sum.inl.injEq]
      by_cases e : j = i
      · subst e; rw [update_self]
        constructor
        · rintro (⟨_, _, -, rfl, e, -⟩ | ⟨h, h', rfl⟩ | h); exacts [.inl ⟨by omega, hn.1, e⟩, .inl ⟨by omega, h', rfl⟩, .inr h]
        · rintro (⟨h, h', rfl⟩ | h)
          swap; · exact .inr (.inr h)
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl; exacts [.inr (.inl ⟨h, h', rfl⟩), .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩]
      · simp [e]
    · cases x <;> cases q
      simp [bump]
  · have := W.noted j n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | h'); exacts [.inl ⟨y, e ▸ h', rfl, rfl, rfl⟩, .inr h']
    · rintro (⟨y', h', rfl, rfl, e⟩ | h'); exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr h']
  · by_cases q : j = i
    · subst q
      refine ⟨by simp, by simp, fun n' hn h1 => ?_⟩
      simp only [update_self, Set.mem_insert_iff]
      by_cases en : n' = n
      · exact .inl en
      refine .inr ((S j).2.2 _ ?_ h1)
      rcases hx with ⟨rfl, rfl, -⟩ | ⟨q, -⟩
      · rw [show bump k j (.inl (cmd (k j))) = update k j (k j + 1) from if_pos rfl, update_self] at hn; omega
      · cases x <;> cases q; exact hn
    · have : bump k i x j = k j := by unfold bump; split_ifs; exacts [update_of_ne q .., rfl]
      simp only [update_of_ne q, this]; exact S j
end
section
variable {l : T.suite.Local} {e : T.suite.Proof}
/-- The state of the game as far as party 0 goes: it started its runs below `n`. -/
def Lone (cmd : ℕ → Command τ) (u : Rest T) (c : Cfg T) (n : ℕ) (notes : List (ℕ × ℕ × Note τ)) (M : Machine) (l₀ : T.suite.Local) (b : Prep) : Prop :=
  ∃ k m l, k 0 = n ∧ m 0 = M ∧ l 0 = l₀ ∧ At cmd u c k notes m l b
variable {cmd : ℕ → Command τ} {u : Rest T} {c : Cfg T} {n₀ : ℕ} {notes : List (ℕ × ℕ × Note τ)} {M M' : Machine} {b b' : Prep} {x : Command τ ⊕ In}
  (A : Lone cmd u c n₀ notes M l b) (one : One cmd) (hn : Low n)
include A one hn
theorem lone_go {ok l₁ o nt acts ms l₂} (due : x = .inl (cmd n) ∧ n₀ = n ∧ e = .none ∨ x.isRight ∧ n₀ = n + 1) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (h₁ : Cx σ 0 (hear 0 l e) (ok, l₁)) (h₂ : Runs σ.tab 0 ok e (M.step 0 n x) b [] (((o, nt), M'), b', acts))
    (h₃ : Cx σ 0 (emitAll (emit 0 n e) acts l₁) (ms, l₂)) :
    Gets σ (go 0 n x e) c fun r c' => r = (o, ms) ∧ Lone cmd u c' (n + 1) (nt.map (0, n, ·) ++ notes) M' l₂ b' := by
  obtain ⟨k, m, L, rfl, rfl, rfl, A⟩ := A
  refine (can_go hn (by decide) A one (due.imp (fun q => ⟨q.1, q.2.1.symm, q.2.2⟩) fun q => ⟨q.1, by omega⟩) ho h₁ h₂ h₃).mono fun _ _ ⟨q, _, A⟩ =>
    ⟨q, _, _, _, ?_, update_self .., update_self .., A⟩
  rcases due with ⟨rfl, q, -⟩ | ⟨q, q'⟩
  · simp [bump, q]
  · obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q; exact q'
/-- A round of sums, where party 0 may first take over the history of another run. -/
theorem can_summed {o nt v w} {m : Option ℕ} (due : x = .inl (cmd n) ∧ n₀ = n ∨ x.isRight ∧ n₀ = n + 1) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (hp : Duo p) (r : level old p = j) (U : Idle old l j) (hh : l.hist (m.getD n) = h)
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (M.step 0 n x) b [] (((o, nt), M'), b', m.toList.map .follow ++ [.send p.at v])) :
    Gets σ (summed n x (p.at, h) w) c fun y c' => y = v + w ∧ ∃ l', l'.hist n = h ∧ Idle old l' (j + 1) ∧
      Lone cmd u c' (n + 1) (nt.map (0, n, ·) ++ notes) M' l' b' := by
  have due' := due.imp_left fun q => (⟨q.1, q.2, rfl⟩ : _ ∧ _ ∧ (Proof.none : T.suite.Proof) = .none)
  have fin (y : Val) : v + y + (w + -y) = v + w := by abel
  cases m with
  | none =>
    obtain ⟨s₀, t₀⟩ := emit_send (σ := σ) (n := n) (e := .none) hp U r v
    refine (lone_go A one hn due' ho (.ret _ _) h₂ (all_one s₀)).then ?_
    rintro _ c ⟨rfl, A⟩
    exact .need rfl (.pure ⟨by rw [show l.hist n = h from hh]; exact fin _, _, by exact hh, t₀, A⟩)
  | some m =>
    let up := l.after 0 n .none (.follow m : Act rounds Val F)
    have q : up.hist n = h := (update_self ..).trans hh
    obtain ⟨s₀, t₀⟩ := emit_send (σ := σ) (n := n) (l := up) (e := .none) hp U r v
    refine (lone_go A one hn due' ho (.ret _ _) h₂ (all_two (r := (.none, up)) (.ret _ _) s₀)).then ?_
    rintro _ c ⟨rfl, A⟩
    exact .need rfl (.pure ⟨by rw [q]; exact fin _, _, by exact q, t₀, A⟩)
theorem can_checked {y : In} {δ δ₂} {M₂ M₃ : Machine} (hk : n₀ = n + 1) (hp : Duo p) (r : level old p = j) (a : p.attempt = none) (U : Idle old l j)
    (hh : l.hist n = h) (sum : δ + δ₂ = 0) (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (M.step 0 n (.inr y)) b [] (((none, []), M'), b, [.commit p.at δ]))
    (g : M'.step 0 n (.inr .committed) = M'.given (act (.release p.at)) M₂.quiet)
    (h₃ : ∀ (ok : Prop) (e : T.suite.Proof), ok → e.passes = some p.at → Runs σ.tab 0 ok e (M₂.step 0 n (.inr .go)) b [] (((none, []), M₃), b, [.passes p.at])) :
    Gets σ (checked n y (p.at, h) δ₂) c fun h' c' => ∃ l', l'.hist n = h' ∧ Idle old l' (j + 1) ∧ Lone cmd u c' (n + 1) notes M₃ l' b := by
  obtain ⟨ok, l₁, l₂, ok', l₃, y₀, a₀, r₀, y₁, a₁, q, U'⟩ := check (σ := σ) hp U r a hh sum
  refine (lone_go A one hn (.inr ⟨by rfl, hk⟩) (by exact trivial) (.ret _ _) h₂ (all_one (emit_commit hp U r a hh δ))).then ?_
  rintro _ c ⟨rfl, k, m, L, e₀, e₁, e₂, A⟩
  refine .need rfl ((can_hash A _ _ _).then ?_)
  rintro _ c ⟨rfl, A⟩
  refine (lone_go (M' := M₂) (nt := []) ⟨k, m, L, e₀, e₁, e₂, A⟩ one hn (.inr ⟨by rfl, rfl⟩) (by exact trivial) a₀ (by rw [g]; exact run_release y₀ rfl) (all_one r₀)).then ?_
  rintro _ c ⟨rfl, A⟩
  refine .need rfl ?_
  simp only [pick_self]
  obtain ⟨_, p₀⟩ := emit_passes (σ := σ) (n := n) (l := l₃) hp
  refine (lone_go A one hn (.inr ⟨by rfl, rfl⟩) (by exact trivial) a₁ (h₃ ok' _ y₁ rfl) (all_one p₀)).then ?_
  rintro _ c ⟨-, A⟩
  exact .pure ⟨_, q, U', A⟩
end
section
variable {s g : ℕ → Fetched} {me me₀ : Fetched} {x : Draw} {X : Batch} {b : Prep} {p : Pick}
theorem can_sign (msg : Bytes) (F : Fine σ.tab x.A x.s msg p) (ne : 2 ≠ old) (K : Keyed s me₀ x) (Y : Tried g me X) {u : Rest T} (hl : u.2.1 2 a₀) {c : Cfg T} {N l notes}
    (hn : b.named 2 = some (bat x old, N)) (hd : b.drawn 2 = some g) (hf : ∀ i, (i, 2, false) ∉ b.fetched)
    (U : Idle old l 16) (h1 : l.hist 2 = []) (A : Lone (cmd x old msg) u c 2 notes (held old s x 0) l b) :
    Gets σ (sign (keyOn x) old Witness.level me x.M (modq x.s.1) msg) c fun _ c' => ∃ k, k 0 = 5 ∧ Told (cmd x old msg) c'.log k
      ((0, 4, .signature (sig x.A x.s p)) :: (0, 3, .release []) :: notes) := by
  have one := one (x := x) (old := old) msg
  have duo (a L) : Duo ⟨2, bat x old, a, L⟩ := ⟨rfl, rfl⟩
  let y := X.tries a₀; let ρ := row; let pub := (g 0).pub a₀
  have l₀ : (g 0).lifted true a₀ = (-liftVec kit.size.lift₁ pub.1 0, -liftVec kit.size.lift₂ pub.2 0) := by
    rw [Fetched.lifted, Y.nonce.1, Y.rest.1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₂ : me.lifted false a₀ = 0 := by
    rw [Fetched.lifted, Y.nonce.2, Y.own.1]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W : Fin 768 → Fp := packed x.A ((g 0).lifted true a₀)
  have hW : unpack W + pubDigits x.A pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits]
    rw [← zero_sub (liftVec _ pub.1 0), app_sub, app_zero, zero_sub, ← neg_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 a₀).2.2 + (me.batch.2.2 a₀).2.2 = y.mw := congrArg (·.2.2) Y.first
  have ts : ((g 0).batch.2.2 a₀).2.1 + (me.batch.2.2 a₀).2.1 = y.test ρ X.M.1 := congrArg (·.2.1) Y.first
  have rs : ((g 0).batch.2.2 a₀).1 + (me.batch.2.2 a₀).1 = ((X.total ρ).2.2 a₀).1 := congrArg (·.1) Y.first
  refine (can_oracle _ _).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  rw [F.mat]
  refine (can_summed (m := none) A one (by decide) (.inl ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U h1
    (b₀ msg F (N := N) ne (by simp [Prep.may, hn, hf, Task.S]) hd)).then ?_
  rintro _ c ⟨rfl, l, h1, U, A⟩
  rw [first_0, (K.wide 0 (by omega)).2]
  generalize e : (g 0).batch.first _ _ + me.batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights Fp (by decide), one_smul, Y.load]
  have hw : d .dw a₀ = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₂, Witness.packed_zero]
    rw [← mw]; abel
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have hD₁ : X.M.1 + D.1 = keyVec x.s := by rw [hD, Prod.fst_sub, K.key, add_sub_cancel]; rfl
  refine (can_checked A one (by decide) rfl (duo _ _) (by simp [level, ne]) rfl U h1 (by
    rw [← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, Y.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    have := keyError_true x.s x.M.2.1 D j
    rw [← K.key, hD, sub_sub_cancel] at this
    rw [hD, this, mul_zero]) (b₁ D dw) (b₂ _) fun _ _ => b₃ D dw).then ?_
  rintro h c ⟨l, hh, U, A⟩
  refine (can_summed (m := some 2) (j := 25) A one (by decide) (.inl ⟨rfl, rfl⟩) (by exact hl) (duo _ _) (by simp [level, ne]) (U.mono (show 16 + 1 + 1 ≤ 25 by decide))
    hh (o₀ D dw msg F)).then ?_
  rintro _ c₁ ⟨rfl, l, hh, U, A⟩
  have eW : (tr g x old 0).openW ((bat x old).first 0) (dw a₀) + (me.attempt false x.A a₀).openW false (dw a₀) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  simp only [← Field.of_add, Field.of_self, eW]
  have hW₂ : unpack W + (me.attempt false x.A a₀).pub = 0 := by rw [← hW]; exact congrArg (unpack W + pubDigits _ ·) Y.pub
  refine (can_open msg F _ D.1 W hW₂ c₁).then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (can_summed (m := none) A one (by decide) (.inr ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U hh (o₁ D dw msg F W hW)).then ?_
  rintro _ c₂ ⟨rfl, l, hh, U, A⟩
  have eV : (∑ k, vCoef ρ p.c D.1 k * (tr g x old 0).test k + if (bat x old).first 0 then vConst ρ p.c D.1 else 0) +
      (∑ k, vCoef ρ p.c D.1 k * (me.attempt false x.A a₀).test k + 0) = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k := by
    simp only [first_0, if_true, add_zero, ← ts, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 : vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k =
      (linearForm p.c (cross row 0 x.s) (gram row x.s) : ℤ) + 2 ^ 41 := by
    rw [Try.sum_test y scales p.c hD₁, Y.vals.1, Y.vals.2.2, Y.vals.2.1, add_zero]; norm_num
  simp only [← Field.of_add, Field.of_self, ρ, eV]
  refine (can_summed (m := none) A one (by decide) (.inr ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U hh (o₂ D dw msg F _ _)).then ?_
  rintro _ c₃ ⟨rfl, l, hh, U, A⟩
  have eM (v) (hv : v = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k) :
      (tr g x old 0).openCheck ρ D.1 p.c (dw a₀) W v + (me.attempt false x.A a₀).openCheck ρ D.1 p.c (dw a₀) W v = -y.Δ.2.1 := by
    have z : y.errors ρ X.M.1 D.1 p.c (W - dw a₀) v = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw, sub_sub_cancel], hv, by rw [hv, v41, Y.vals.2.1]; exact F.gate⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs, Batch.masked_total, z]; simp [y]
  simp only [← Field.of_add, Field.of_self, ρ, eM _ rfl]
  refine (can_summed (m := none) A one (by decide) (.inr ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U hh
    (o₃ D dw msg F ne _ _ _ (congrArg Prod.snd (K.wide 0 (by omega)).2) Y.rest.2)).then ?_
  rintro _ c₄ ⟨rfl, l, hh, U, A⟩
  have eZ : Moulin.reduce ((tr g x old 0).respond p.c ((bat x old).weight Fq 0 • modq x.s.1) (-y.Δ.2.1) +
      (me.attempt false x.A a₀).respond p.c ((bat x old).weight Fq 2 • modq x.s.1 + me.pads.2) (-y.Δ.2.1)) +
      liftVec kit.size.lift₁ (me.pub a₀).1 0 = scale p.c (modq x.s.1) := by
    have two (a b : Vec 5 Fq) : Moulin.reduce (embed a + embed b) = a + b := by
      simpa [add_comm] using response_adds Bool (fun x => if x then b else a) (by simp)
    simp only [Attempt.respond, Fetched.attempt, first_0, l₀, l₂, Prod.fst_zero, zero_add, Y.own.2, add_zero, Y.pub]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero, two, add_assoc (-_),
      ← scale_add, ← add_smul, weights Fq (by decide), one_smul, neg_add_cancel_comm]
  simp only [← Field.of_add, Field.of_self]
  refine (lone_go (n := 4) (o := none) (nt := []) (acts := []) A one (by decide) (.inl ⟨rfl, rfl, rfl⟩) trivial (.ret _ _) (.pure _) (.ret _ _)).then fun _ c₅ ⟨_, A⟩ => ?_
  refine (lone_go (o := none) (nt := [.signature (sig x.A x.s p)]) (acts := [])
    (M' := (((sm s g x 0 old D dw).set 3 none).set 4 (Run.gathering (keyOn x) msg)).set 4 none) A one (by decide) (.inr ⟨rfl, rfl⟩)
    (by exact trivial) (.ret _ _) (by simp only [Machine.step, set_runs]; exact g₁ msg F _ _ _ _ (by rw [Y.pub]; exact hW) eZ) (.ret _ _)).then ?_
  rintro _ c₆ ⟨-, k, _, _, hk, -, -, A'⟩
  exact .pure ⟨k, hk, A'.told⟩
end
structure Told' (cmd : ℕ → Command τ) (w : Played.Plain T) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : ∀ i, w.Corrupt i ↔ i = 2
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ n ≠ 1 ∧ t = cmd n ∨ i = 0 ∧ n = 2 ^ 80 ∧ t = cmd 1
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
theorem Told.plain {cmd} {w : Log (Wired T)} {k notes} (h : Told cmd w k notes) : Told' cmd (plain w) k notes := by
  refine ⟨fun i => Iff.trans ?_ (iff_of_eq (congrFun h.corrupt i)), fun i n t => plain_started.trans (h.started i n t), fun i n y => Iff.trans ?_ (h.noted i n y)⟩
  · simp only [Log.Corrupt, Channels.plain, List.mem_map]
    exact ⟨fun ⟨e, m, q⟩ => by cases e <;> cases q; exact m, fun m => ⟨_, m, rfl⟩⟩
  · simp only [Log.Noted, Channels.plain, List.mem_map]
    exact ⟨fun ⟨_, _, _, ⟨e, m, q⟩, l⟩ => by cases e <;> cases q; exact ⟨_, _, _, m, l⟩, fun ⟨_, _, _, m, l⟩ => ⟨_, _, _, ⟨_, m, rfl⟩, l⟩⟩
theorem signs {x : Draw} {old msg p} {w : Played.Plain T} (F : Fine σ.tab x.A x.s msg p) {k} (hk : k 0 = 5) (W : Told' (cmd x old msg) w k
    [(0, 4, .signature (sig x.A x.s p)), (0, 3, .release []), (0, 2 ^ 80, .token ()), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Flat.logged (MoulinBlock.Active.Free.signed _) (⟨hold x, 0, 4⟩, request (keyOn x) msg) w) True := by
  have near {y : ℕ} (hy : y ∈ (request (keyOn x) msg).signers) : y = 0 ∨ y = 2 := by simpa [request] using hy
  have notes (y) : y ∈ w.notes 0 4 ↔ y = .signature (sig x.A x.s p) := by
    have := W.noted 0 4 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false, show (4 = 3) = False from by (first | decide | exact of_decide_eq_true rfl),
      show (4 = 0) = False from by (first | decide | exact of_decide_eq_true rfl), show (4 = 2 ^ 80) = False from by norm_num, false_and, and_false] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have ok : Hop.eval σ.tab ((protocol caps).verify () (keyOn x) msg (sig x.A x.s p)) := by
    have := F.valid x.sd.rho
    rw [← F.mat x.sd.rho] at this
    rw [key_snd F, ← F.mat x.sd.rho]; exact (Hop.eval_bind σ.tab (call (Oracle.expandA _)) _).mpr this
  have all {γ : Type} {f : γ → Prog (Flat.Ora G₃) (Flat.Ora.Ans _) Prop} (l : List γ) (h : ∀ y ∈ l, Inner σ (f y) True) :
      Inner σ (l.mapM f) (l.map fun _ => True) := by
    induction l with
    | nil => exact .ret _ _
    | cons y l ih => rw [List.mapM_cons]; exact (h y (by simp)).bind ((ih fun z m => h z (by simp [m])).bind (.ret _ _))
  have st : w.Started 0 4 (.coordinate (request (keyOn x) msg)) := (W.started ..).2 (.inl ⟨show 4 < k 0 by omega, by decide, rfl⟩)
  refine (congrArg (Inner σ · True) (if_pos st)).mpr (Inner.bind (a := True) (Inner.bind (all _ fun y m => by obtain rfl := (notes y).1 m; exact verifies ok)
    (.true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (.true ⟨trivial,
      .inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (W.started ..).2 (.inl ⟨by omega, by decide, rfl⟩), (W.noted ..).2 (by simp [request])⟩⟩,
      0, by simp [request], fun y hy => ?_, ⟨[], party.2 ⟨3, (W.started ..).2 (.inl ⟨by omega, by decide, rfl⟩), (W.noted ..).2 (by simp)⟩⟩⟩))
  rw [W.corrupt]
  rcases near hy with rfl | rfl <;> simp
theorem forged {x old msg} {w : Played.Plain T} (e : σ.tab = table) (W : Played.Told' (cmd x old msg) w (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Flat.logged (MoulinBlock.Active.Plain.early _) ⟨hold x, msg, sig0 0⟩ w) True := by
  refine Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))) (.true ⟨trivial,
    .inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (W.started ..).2 ⟨one_pos, rfl⟩, (W.noted ..).2 (by simp [hold])⟩⟩, fun r _ ⟨c, y, p⟩ => ?_⟩)
  obtain ⟨n, -, p⟩ := party.1 p
  simpa using (W.noted ..).1 p
/-- The command under the label `2^80`. -/
theorem can_take {s : ℕ → Fetched} {x : Draw} {b : Prep} (msg) {u : Rest T} {c : Cfg T} {l notes m}
    (A : Played.At (cmd x old msg) u c (upto 1) notes m l b) (hm : m 0 = held old s x 0) :
    Can σ (call (Move.step (S := Real (closed caps T limits 4) T.suite) 0 (2 ^ 80) (.inl (.other (.coin 2 old))))) c fun r c' => (∃ y ∈ r, y.2 ≠ []) ∧
      Lone (cmd x old msg) u c' 2 ((0, 2 ^ 80, .token ()) :: notes) (held old s x 0) (l 0) (b.join 2) := by
  have run : Runs σ.tab 0 False (.none : T.suite.Proof) ((m 0).step 0 (2 ^ 80) (.inl (.other (.coin 2 old)))) b []
      (((none, [.token ()]), m 0), b.join 2, []) := by
    rw [hm]
    simp only [Machine.step, Machine.start, if_pos (show ((held old s x 0).stored old).isSome by rw [stored_0]; rfl)]
    exact .of_eq rfl (by rw [show joins bad (some 0) b 2 = _ from if_pos ⟨0, rfl, by decide⟩])
  obtain ⟨w, st, z, N, ⟨⟩⟩ := c
  obtain ⟨W, S, rfl, t⟩ := A
  have few (i) : upto 1 i ≤ 1 := by unfold upto; split <;> omega
  have ok' : ¬ w.Corrupt 0 ∧ (rulesOf T).allows w 0 (2 ^ 80) (.inl (.other (.coin 2 old))) ∧ (True → ∀ t, ¬ w.Started 0 (2 ^ 80) t) := by
    refine ⟨W.corrupt ▸ (show ¬ (0 : ℕ) = 2 by decide), ?_, fun _ t s => ?_⟩
    · refine (Set.encard_le_encard fun y hy => ?_).trans (Set.encard_le_one_iff_subsingleton.2 (one (x := x) (old := old) msg))
      obtain ⟨h', S, msg, hy | ⟨j, n', q⟩⟩ := hy
      · cases hy
      · exact ⟨_, _, _, _, ((W.started ..).1 (plain_started.1 q)).2.symm⟩
    · have := ((W.started ..).1 s).1; have := few 0; omega
  have es : st 0 = ((m 0, (st 0).1.2), l 0) := Prod.ext (Prod.ext (S 0).1 rfl) (S 0).2.1
  have go : Goes σ (((Wired T).step 0 (2 ^ 80) (.inl (.other (.coin 2 old))) () (st 0)).serve ((Wired T).link bad 0) ((u.1, (b, u.2.1), u.2.2), N, ()))
      ((((none, []), [.token ()]), (m 0, insert (2 ^ 80) (st 0).1.2), l 0), (u.1, (b.join 2, u.2.1), u.2.2), N, ()) := by
    rw [es]
    erw [serve_seq]
    refine Walk.bind (a := ((False, l 0), (u.1, (b, u.2.1), u.2.2), N, ())) (.ret _ _) ?_
    erw [serve_seq]
    exact Goes.bind (a := (((((none, [Note.token (τ := τ) ()]), m 0, insert (2 ^ 80) (st 0).1.2), []), (u.1, (b.join 2, u.2.1), u.2.2), N, ())))
      (step_on (x := .inl (.other (.coin 2 old))) (r := (((none, [.token ()]), m 0), b.join 2, [])) (show (0 : ℕ) ≠ 2 by decide) nofun u.1 u.2.2 (N, ()) trivial run) (.ret _ _)
  refine ⟨some ((none, []), [.token ()]), ⟨w.add (.step 0 (2 ^ 80) (.inl (.other (.coin 2 old))) (none, []) [.token ()]),
    update st 0 ((m 0, insert (2 ^ 80) (st 0).1.2), l 0), (u.1, (b.join 2, u.2.1), u.2.2), N, ()⟩, ?_, ⟨_, rfl, nofun⟩,
    update (upto 1) 0 2, m, l, rfl, hm, rfl, ⟨?_, fun j n' t => ?_, fun j n' y => ?_⟩, fun j => ?_, rfl, t⟩
  · rw [serve_call]
    show Goes σ (((rulesOf T).answer (.step 0 (2 ^ 80) (.inl (.other (.coin 2 old)))) _).bind fun r => .ret (r.1, r.2)) _
    rw [Model.answer, if_pos ⟨ok'.1, ok'.2.1, fun _ => ok'.2.2 trivial⟩]
    refine Goes.bind (a := (some ((none, []), [.token ()]), _)) (Goes.bind (a := ()) (.draw () (mem_pure _) (.ret _ _)) ?_) (.ret _ _)
    dsimp only
    rw [W.corrupt]
    exact Walk.bind go (by convert Walk.pure _ _)
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans W.corrupt
  · have := W.started j n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    have f := few j
    constructor
    · rintro (⟨_, _, rfl, rfl, e, -⟩ | ⟨h, rfl⟩)
      · exact .inr ⟨rfl, rfl, Sum.inl.inj e⟩
      · refine .inl ⟨?_, by omega, rfl⟩
        by_cases e : j = 0
        · subst e; rw [update_self]; omega
        · rwa [update_of_ne e]
    · rintro (⟨h, h', rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · refine .inr ⟨?_, rfl⟩
        by_cases e : j = 0
        · subst e; rw [update_self] at h; show n' < 1; omega
        · rwa [update_of_ne e] at h
      · exact .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  · have := W.noted j n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, rfl⟩, h'⟩ | h'); exacts [.inl ⟨rfl, rfl, List.mem_singleton.1 h'⟩, .inr h']
    · rintro (⟨rfl, rfl, rfl⟩ | h'); exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, List.mem_singleton_self _⟩, .inr h']
  · by_cases e : j = 0
    · subst e
      refine ⟨by simp, by simp, fun n' hn h1 => ?_⟩
      rw [update_self] at hn
      simp only [update_self]
      exact .inr ((S 0).2.2 _ (by show n' < 1; omega))
    · simp only [update_of_ne e]; exact ⟨(S j).1, (S j).2.1, fun n h _ => (S j).2.2 n h⟩
end Block.Active.Bought.Freed
