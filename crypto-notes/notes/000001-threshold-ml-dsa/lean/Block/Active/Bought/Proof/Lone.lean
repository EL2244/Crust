import Block.Active.Bought.Proof.Keygen
/-! # Rounds in which party 0 is the only honest party -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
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
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {β : Type} {j n old : ℕ} {l : T.suite.Local} {e : T.suite.Proof} {p : Place} {h : T.suite.Hist}
/-- Parties 0 and 2 compute, and nobody watches. -/
def Duo (p : Place) : Prop := p.task.S = {0, 2} ∧ rounds.watchers p = ∅
theorem Duo.member (h : Duo p) : rounds.Member 0 p.at :=
  ⟨show 0 ∈ p.task.S by rw [h.1]; simp, (card_le_card (t := {0, 2}) fun x hx => by
    rw [@mem_union _ (_)] at hx
    exact hx.elim (fun m => h.1 ▸ m) fun m => by rw [show rounds.watchers p.at.1 = ∅ from h.2] at m; cases m).trans (show _ ≤ 256 by decide)⟩
theorem peer : (({0, 2} : Finset ℕ).erase 0).sort (· ≤ ·) = [2] := by rw [show ({0, 2} : Finset ℕ).erase 0 = {2} by decide, sort_singleton]
theorem cx_peer {S : Finset ℕ} (hS : S = {0, 2}) (x : ℕ → T.suite.Input) (f : ℕ → T.suite.Stream → β) :
    Cx σ 0 (((S.erase 0).sort (· ≤ ·)).mapM fun j => f j <$> stream j (x j)) [f 2 (known (x 2))] := by
  rw [hS, peer]
  exact Walk.mapM (h := chan σ 0) (s := ()) (f := fun j => f j <$> stream j (x j)) (v := fun j => f j (known (x j))) [2] fun j hj =>
    Walk.map _ (Walk.call (x := Prim.stream j (x j)) ⟨(if_pos (List.mem_singleton.1 hj)).symm, fun q => (q (List.mem_singleton.1 hj)).elim⟩)
section
variable {v : T.suite.View} (hS : v.1.2 = {0, 2})
include hS
theorem cx_tags (lab) : Cx σ 0 (tagsTo 0 lab v v.1.2) [(known (lab, 0, 2, v)).2.2] := cx_peer hS (fun j => (lab, 0, j, v)) fun _ y => y.2.2
theorem cx_zero {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (lab) : Cx σ 0 (zeroShare 0 read lab v v.1.2) (read (known (lab, 0, 2, v))) := by
  have := (cx_peer (σ := σ) hS (fun j => (lab, min 0 j, max 0 j, v)) fun j y => if 0 < j then read y else -read y).map List.sum
  rw [List.sum_singleton] at this
  exact this
theorem cx_tagged {lab tags} (h' : tags 2 = (known (lab 2, 2, 0, v)).2.2) : Cx σ 0 (tagged 0 lab v tags) True := by
  have := (cx_peer (σ := σ) hS (fun j => (lab j, j, 0, v)) fun _ y => y.2.2).map fun ts => ts = listOf (v.1.2.erase 0) tags
  exact (congrArg (Cx σ 0 _) (eq_true (by rw [listOf, hS, peer, List.map_singleton, h']))).mp this
end
theorem emit_send (hp : Duo p) (U : Idle old l j) (r : level old p = j) (v) :
    Cx σ 0 (emit 0 n e l (.send p.at v)) (.padded (v + (known (.pad, 0, 2, p.at, l.hist n)).1), l.after 0 n e (.send p.at v : Act rounds Val F)) ∧
    Idle old (l.after 0 n e (.send p.at v : Act rounds Val F)) (j + 1) := by
  refine ⟨?_, fun a ha => ⟨fun x => x.elim (U a (by omega)).1 fun x => ?_, (U a (by omega)).2⟩⟩
  · rw [emit, if_pos ⟨hp.member, (U _ r.ge).1⟩]
    exact (cx_zero (v := (p.at, l.hist n)) hp.1 _ _).map _
  · rw [x] at ha; exact absurd (r ▸ ha : level old p + 1 ≤ level old p) (by omega)
theorem emit_passes (hp : Duo p) : ∃ y, Cx σ 0 (emit 0 n e l (.passes p.at)) (y, l.after 0 n e (.passes p.at : Act rounds Val F)) := by
  simp only [emit, if_pos (show 0 ∈ p.at.2 from hp.member.1)]
  rw [show p.at.1.task.receivers.elim ∅ (·.parties) = ∅ from hp.2, tagsTo, erase_empty, sort_empty]; exact ⟨_, .ret _ _⟩
/-- The commitment of party 0 to the share `δ`. -/
def sealed (p : Place) (h : T.suite.Hist) (δ : F) : T.suite.Com := (default, 0 + shareBits (δ + (known (.check, 0, 2, p.at, h)).2.1))
theorem emit_commit (hp : Duo p) (U : Idle old l j) (r : level old p = j) (a : p.attempt = none) (hh : l.hist n = h) (δ) :
    Cx σ 0 (emit 0 n e l (.commit p.at δ)) (.commitment (sealed p h δ) [(known (.commitment (sealed p h δ), 0, 2, p.at, h)).2.2],
      l.vow n p.at (sealed p h δ) default) := by
  rw [emit, if_pos ⟨hp.member, (U _ r.ge).2.2.2.2 a⟩, hh]
  refine Walk.bind (cx_zero (v := (p.at, h)) hp.1 _ _) (.draw default (mem_unif _) (.ask (default, 0) () rfl ?_))
  show Cx σ 0 (tagsTo 0 _ _ _ >>= _) _
  exact Walk.bind (cx_tags (v := (p.at, h)) hp.1 _) (.ret _ _)
/-- After its commitment party 0 releases on the true list, and the openings then let it pass. -/
theorem check (hp : Duo p) (U : Idle old l j) (r : level old p = j) (a : p.attempt = none) (hh : l.hist n = h) {δ y : F}
    (sum : δ + y = 0) : let c : T.suite.Com := (default, 0 + shareBits (y + beside (·.2.1) .check (p.at, h)))
    let L := pick (sealed p h δ) c c; let h' := h ++ [.inl (listOf p.at.2 L)]
    let e := Proof.commitments p.at L fun _ => (known (.commitment c, 2, 0, p.at, h)).2.2
    let e' := Proof.openings p.at (fun _ => default) fun _ => (known (.opening default, 2, 0, p.at, h')).2.2
    ∃ ok l₁ l₂ ok' l₃, ok ∧ Cx σ 0 (hear 0 (l.vow n p.at (L 0) default) e) (ok, l₁) ∧
      Cx σ 0 (emit 0 n e l₁ (.release p.at)) (.opening default [(known (.opening default, 0, 2, p.at, h')).2.2], l₂) ∧
      ok' ∧ Cx σ 0 (hear 0 l₂ e') (ok', l₃) ∧ (l₃.after 0 n e' (.passes p.at : Act rounds Val F)).hist n = h' ++ [.inr (listOf p.at.2 fun _ => default)] ∧
        Idle old (l₃.after 0 n e' (.passes p.at : Act rounds Val F)) (j + 1) := by
  intro c L h' e e'
  obtain ⟨-, -, got, dead, -⟩ := U p.at r.ge
  let l₀ := l.vow n p.at (L 0) default
  have own : l₀.own p.at = some (h, L 0, default) := by simp only [l₀, Local.vow, update_self, hh]
  let l₁ : T.suite.Local := { l₀ with dead := fun b => l₀.dead b ∨ b = p.at ∧ ¬ (True ∧ True) }
  let l₂ : T.suite.Local := { l₁ with got := update l₁.got p.at (some L), hist := update l₁.hist n h' }
  have after : l₁.after 0 n e (.release p.at : Act rounds Val F) = l₂ := by simp only [Local.after, show l₁.own p.at = _ from own, e]; rfl
  have basis (D) : ({ l₂ with dead := D } : T.suite.Local).basis 0 p.at (fun _ => default) = some (h, L) := by
    refine (if_neg (by convert not_lt.2 hp.member.2)).trans ?_
    simp [l₂, show l₁.own p.at = _ from own]
  let x := pick (δ + (known (T := T) (.check, 0, 2, p.at, h)).2.1) (y + beside (T := T) (·.2.1) .check (p.at, h)) (y + beside (T := T) (·.2.1) .check (p.at, h))
  have xs : Cx σ 0 ((p.at.2.sort (· ≤ ·)).mapM fun j => Suite.opened p.at j (L j) default) ((p.at.2.sort (· ≤ ·)).map fun j => some (x j)) :=
    Walk.mapM _ fun j _ => by
      have q : L j = (default, 0 + shareBits (x j)) := by simp only [L, x, Played.pick]; split_ifs <;> rfl
      refine .ask (default, 0) () rfl ((congrArg (fun u => Cx σ 0 (.ret u) (some (x j))) ?_).mp (Walk.ret (some (x j)) ()))
      rw [q]; refine ((if_pos rfl).trans ?_).symm; simp only [zero_add, sub_zero]; exact T.suite.dec_enc _
  refine ⟨True ∧ True, l₁, l₂, _, _, ⟨trivial, trivial⟩, ?_, ?_, ?_, (by
    simp only [e', hear, basis l₂.dead]
    rw [if_neg (fun q => q.elim dead fun q => q.2 ⟨trivial, trivial⟩)]
    exact Walk.bind (cx_tagged (v := (p.at, h')) hp.1 rfl) (Walk.bind xs (.ret _ _))), ?_, fun y hy => ?_⟩
  · simp only [e, hear, show (l.vow n p.at (L 0) default).own p.at = _ from own]
    have no : ¬ ((l.vow n p.at (L 0) default).dead p.at ∨ ((l.vow n p.at (L 0) default).got p.at).isSome) := fun q =>
      q.elim dead fun q => by rw [show (l.vow n p.at (L 0) default).got p.at = none from got] at q; cases q
    rw [if_neg no]
    exact Walk.bind (cx_tagged (v := (p.at, h)) hp.1 rfl) (.ret _ _)
  · simp only [emit, show l₁.own p.at = _ from own, after]
    rw [show l₂.hist n = h' by simp only [l₂, update_self]]
    exact (cx_tags (v := (p.at, h')) hp.1 _).map _
  · refine ⟨trivial, by simp, ?_⟩
    rw [show p.at.2 = {0, 2} from hp.1, sort_insert _ (by simp) (by simp), sort_singleton]
    simp only [List.map_cons, List.map_nil, Option.getD_some, List.sum_cons, List.sum_nil, add_zero, x, Played.pick, beside, if_true, ite_self,
      show (2 = 0) = False by simp, if_false]
    rw [add_add_add_comm, sum, add_neg_cancel, add_zero]
  · simp only [e', Local.after, basis, update_self, h', List.append_assoc, List.singleton_append]
  · have ne : y ≠ p.at := fun e => by rw [e] at hy; exact absurd (r ▸ hy : level old p + 1 ≤ level old p) (by omega)
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := U y (by omega)
    simp only [e', Local.after, basis]
    refine ⟨g₁, (update_of_ne ne ..).trans g₂, (update_of_ne ne ..).trans g₃, fun q => q.elim (·.elim g₄ fun q => ne q.1) fun q => ne q.1,
      fun e u => u.elim (g₅ e) fun u => ?_⟩
    have h₁ : y.1.sid = p.sid := congrArg Prod.fst u
    have h₂ : y.1.view.length = p.view.length := congrArg Prod.snd u
    simp only [level, e, a, h₁, h₂] at hy r; omega

/-- The state of the game as far as party 0 goes: it started its runs below `n`. -/
def Lone (cmd : ℕ → Command τ) (u : Rest T) (c : Cfg T) (n : ℕ) (notes : List (ℕ × ℕ × Note τ)) (M : Machine) (l₀ : T.suite.Local) (b : Prep) : Prop :=
  ∃ k m l, k 0 = n ∧ m 0 = M ∧ l 0 = l₀ ∧ At cmd u c k notes m l b
variable {cmd : ℕ → Command τ} {u : Rest T} {c : Cfg T} {n₀ : ℕ} {notes : List (ℕ × ℕ × Note τ)} {M M' : Machine} {b b' : Prep} {x : Command τ ⊕ In}
  (A : Lone cmd u c n₀ notes M l b) (one : One cmd)
include A one
theorem lone_go {ok l₁ o nt acts ms l₂} (due : x = .inl (cmd n) ∧ n₀ = n ∧ e = .none ∨ x.isRight ∧ n₀ = n + 1) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (h₁ : Cx σ 0 (hear 0 l e) (ok, l₁)) (h₂ : Runs σ.tab 0 ok e (M.step 0 n x) b [] (((o, nt), M'), b', acts))
    (h₃ : Cx σ 0 (emitAll (emit 0 n e) acts l₁) (ms, l₂)) :
    Gets σ (go 0 n x e) c fun r c' => r = (o, ms) ∧ Lone cmd u c' (n + 1) (nt.map (0, n, ·) ++ notes) M' l₂ b' := by
  obtain ⟨k, m, L, rfl, rfl, rfl, A⟩ := A
  refine (can_go (by decide) A one (due.imp (fun q => ⟨q.1, q.2.1.symm, q.2.2⟩) fun q => ⟨q.1, by omega⟩) ho h₁ h₂ h₃).mono fun _ _ ⟨q, _, A⟩ =>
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
    refine (lone_go A one due' ho (.ret _ _) h₂ (all_one s₀)).then ?_
    rintro _ c ⟨rfl, A⟩
    exact .need rfl (.pure ⟨by rw [show l.hist n = h from hh]; exact fin _, _, by exact hh, t₀, A⟩)
  | some m =>
    let up := l.after 0 n .none (.follow m : Act rounds Val F)
    have q : up.hist n = h := (update_self ..).trans hh
    obtain ⟨s₀, t₀⟩ := emit_send (σ := σ) (n := n) (l := up) (e := .none) hp U r v
    refine (lone_go A one due' ho (.ret _ _) h₂ (all_two (r := (.none, up)) (.ret _ _) s₀)).then ?_
    rintro _ c ⟨rfl, A⟩
    exact .need rfl (.pure ⟨by rw [q]; exact fin _, _, by exact q, t₀, A⟩)
theorem can_checked {y : In} {δ δ₂} {M₂ M₃ : Machine} (hk : n₀ = n + 1) (hp : Duo p) (r : level old p = j) (a : p.attempt = none) (U : Idle old l j)
    (hh : l.hist n = h) (sum : δ + δ₂ = 0) (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (M.step 0 n (.inr y)) b [] (((none, []), M'), b, [.commit p.at δ]))
    (g : M'.step 0 n (.inr .committed) = M'.given (act (.release p.at)) M₂.quiet)
    (h₃ : ∀ (ok : Prop) (e : T.suite.Proof), ok → e.passes = some p.at → Runs σ.tab 0 ok e (M₂.step 0 n (.inr .go)) b [] (((none, []), M₃), b, [.passes p.at])) :
    Gets σ (checked n y (p.at, h) δ₂) c fun h' c' => ∃ l', l'.hist n = h' ∧ Idle old l' (j + 1) ∧ Lone cmd u c' (n + 1) notes M₃ l' b := by
  obtain ⟨ok, l₁, l₂, ok', l₃, y₀, a₀, r₀, y₁, a₁, q, U'⟩ := check (σ := σ) hp U r a hh sum
  refine (lone_go A one (.inr ⟨by rfl, hk⟩) (by exact trivial) (.ret _ _) h₂ (all_one (emit_commit hp U r a hh δ))).then ?_
  rintro _ c ⟨rfl, k, m, L, e₀, e₁, e₂, A⟩
  refine .need rfl ((can_hash A _ _ _).then ?_)
  rintro _ c ⟨rfl, A⟩
  refine (lone_go (M' := M₂) (nt := []) ⟨k, m, L, e₀, e₁, e₂, A⟩ one (.inr ⟨by rfl, rfl⟩) (by exact trivial) a₀ (by rw [g]; exact run_release y₀ rfl) (all_one r₀)).then ?_
  rintro _ c ⟨rfl, A⟩
  refine .need rfl ?_
  simp only [pick_self]
  obtain ⟨_, p₀⟩ := emit_passes (σ := σ) (n := n) (l := l₃) hp
  refine (lone_go A one (.inr ⟨by rfl, rfl⟩) (by exact trivial) a₁ (h₃ ok' _ y₁ rfl) (all_one p₀)).then ?_
  rintro _ c ⟨-, A⟩
  exact .pure ⟨_, q, U', A⟩
end Block.Active.Bought
