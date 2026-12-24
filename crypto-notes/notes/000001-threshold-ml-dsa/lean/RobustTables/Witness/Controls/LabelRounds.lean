import RobustTables.Witness.Controls.LabelPrepare
import RobustTables.Witness.Controls.Serve

/-! # Controls: all signers of a list send List, Mask and Release, and the sums show the chain of the first body -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady)
open MoulinTables.Wire.Witness.Controls (oracles release sentBy Fits named drawn values_same clear known clear_eq fixed_sendBy named_true chain_eq)
variable {p : Profile} {X : Firm p} {γ : Type}

/-- Runs `f` for each party in turn, and keeps the results. -/
def collect [Zero γ] (f : p.Party → X.Player γ) : List p.Party → X.Player (p.Party → γ)
  | [] => pure 0
  | j :: js => do let x ← f j; let m ← collect f js; pure (update m j x)
/-- List, Mask and Release on one position by all signers, with the values that the sums show. It gives the last view and the sums of the last messages. -/
def rounds (js : List p.Party) (l : Listing p) : X.Player (View p × Terms X.R) := do
  let κ ← collect (fun j => do pure (coinOf (← plain (.list j l)).2)) js
  let toss := invFun X.R.enc (∑ j ∈ l.signers, κ j)
  let m ← collect (fun j => do pure (mailOf (← plain (.step j l.coin toss [] 1)).2)) js
  let D := (∑ j ∈ l.signers, (m j).1).2.1 0
  let m' ← collect (fun j => do pure (mailOf (← plain (.step j l.coin toss [D] 0)).2)) js
  pure (release l toss 1 [D] 0, ∑ j ∈ l.signers, (m' j).1)
/-- Party `j` stands at `o` on the list `n`. -/
def Stands (W : X.Held) (j : p.Party) (n : Name) (o : Open p) : Prop := W.desk.book.lists j n = some o ∧ W.seen j n = some o ∧ (j, n) ∈ W.holds
/-- What the rounds keep. -/
def Kept (W : X.Held) (V : Vault p) (s : X.State) : Prop := Same V s.2.2 ∧ s.2.1.desk.setting = W.desk.setting ∧ s.2.1.desk.book.key = W.desk.book.key ∧
  s.2.1.desk.book.took = W.desk.book.took ∧ s.2.1.answered = W.answered ∧ s.2.1.signed = W.signed ∧ s.2.1.opened = W.opened

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {ε : ℝ} {F : X.Front} {W W' : X.Held} {V : Vault p} {c : Chal}
theorem collect_ends [Zero γ] {f : p.Party → X.Player γ} {I : X.State → Prop} {A B : p.Party → X.State → Prop} {val : p.Party → γ} {js : List p.Party}
    (nd : js.Nodup) (one : ∀ j ∈ js, ∀ s, I s → A j s → Ends r C C' Q G key
      (fun x t => x = val j ∧ I t ∧ B j t ∧ ∀ i, i ≠ j → (A i s → A i t) ∧ (B i s → B i t)) (f j) s) {s} (hI : I s) (hA : ∀ j ∈ js, A j s) :
    Ends r C C' Q G key (fun m t => (∀ j ∈ js, m j = val j) ∧ I t ∧ ∀ j, (j ∈ js ∨ B j s) → B j t) (collect f js) s := by
  induction js generalizing s with
  | nil => exact ends_pure ⟨by simp, hI, by simp⟩
  | cons j js ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    refine ends_then (one j (by simp) s hI (hA j (by simp))) fun x F W V ⟨e, i₁, b₁, keep⟩ => ?_
    refine ends_then (ih nd (fun i hi => one i (by simp [hi])) i₁ fun i hi => (keep i fun e => out (e ▸ hi)).1 (hA i (by simp [hi])))
      fun m F' W' V' ⟨e', i₂, b₂⟩ => ends_pure ⟨fun i hi => ?_, i₂, fun i hi => b₂ i ?_⟩
    · by_cases c : i = j
      · rw [c, update_self, e]
      · rw [update_of_ne c]; exact e' i (by simpa [c] using hi)
    · by_cases c : i = j
      · exact .inr (c ▸ b₁)
      · exact hi.imp (by simp [c]) (keep i c).2
theorem Mailed.kept {W'' : X.Held} {V' V'' j n o} (h : Mailed W' W'' j n o) (k : Kept W V (F, W', V')) (same : Same V' V'') : Kept W V (F, W'', V'') :=
  ⟨k.1.trans same, h.setting.trans k.2.1, h.key.trans k.2.2.1, h.took.trans k.2.2.2.1, h.rest.1.trans k.2.2.2.2.1, h.rest.2.1.trans k.2.2.2.2.2.1,
    h.rest.2.2.trans k.2.2.2.2.2.2⟩
theorem Mailed.stands {j n o} (h : Mailed W W' j n o) : Stands W' j n o ∧ ∀ i, i ≠ j → ∀ o', Stands W i n o' → Stands W' i n o' :=
  ⟨by simp [Stands, h.lists, h.seen, h.holds], fun i hi o' => by simp +contextual [Stands, h.lists, h.seen, h.holds, hi]⟩
/-- A later request to all signers. -/
theorem round_ends {js : List p.Party} {l : Listing p} {o : Open p} {toss D more s} (nd : js.Nodup) (hk : W.desk.book.key = some key.pub) (hl : o.view.list = l)
    (hc : Steady G.H key l.msg c) (h : D.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ l.positions.length ∧ 0 < D.length + more)
    {v : View p} (hv : v = ⟨l, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(D, more)]⟩) (e : o.chals ++ List.replicate more c = [c])
    (k : Kept W V s) (at' : ∀ j ∈ js, Stands s.2.1 j l.coin o) :
    Ends r ∅ C' Q G key (fun m t => (∀ j ∈ js, m j = sentBy id G.table ∅ C' (jobOn key W.desk V l 1 c) v j) ∧ Kept W V t ∧
      ∀ j ∈ js, Stands t.2.1 j l.coin ⟨v, [c], o.chals.length⟩) (collect (fun j => do pure (mailOf (← plain (.step j l.coin toss D more)).2)) js) s := by
  refine (collect_ends (A := fun j s => Stands s.2.1 j l.coin o) (B := fun j s => Stands s.2.1 j l.coin ⟨v, [c], o.chals.length⟩) nd
    (fun j _ ⟨F', W', V'⟩ k st => ?_) k at').mono fun _ _ t => ⟨t.1, t.2.1, fun j hj => t.2.2 j (.inl hj)⟩
  refine on_step (k.2.2.1.trans hk) st.1 hl hc h hv fun _ W'' V'' same m u hu => ends_pure ⟨?_, m.kept k same, e ▸ m.stands.1,
    fun i hi => ⟨m.stands.2 i hi _, m.stands.2 i hi _⟩⟩
  replace hu := send_base hu
  rw [show W'.desk.setting = _ from k.2.1, values_same k.1, e] at hu
  exact (PMF.mem_support_pure_iff _ _).1 (fixed_sendBy id G.table ∅ C' (jobOn key W.desk V l 1 c) v G.H j ▸ hu)

theorem clear_sum (v : View p) (σ : Setting X.R) (m : p.Party → Mail X) : clear ∅ C' v σ m = ∑ j ∈ v.list.signers, (m j).1 := by simp [clear, known]
theorem rounds_ends (ok : X.Fine ∅ C' ε) (three : Threes X) {js : List p.Party} (nd : js.Nodup) (hT : js.length = p.T) {msg} (hc : Steady G.H key msg c)
    (h : Laid Q key F W) (did : ∀ j ∈ js, Joined W j) : let l := oneList js.toFinset msg
    Ends r ∅ C' Q G key (fun y s => (∃ toss D, y.1 = release l toss 1 [D] 0) ∧ Kept W V s ∧ ∀ j ∈ js, Stands s.2.1 j 0 ⟨y.1, [c], 1⟩ ∧
      named l.signers y.2 j = (W.desk.setting [c]).chain C' y.1 (drawn G.table y.1) 0 j) (rounds js l) (F, W, V) := by
  intro l
  have hR := ok.ok.rings
  have hS : #l.signers = p.T := (List.toFinset_card_of_nodup nd).trans hT
  have mem {j} : j ∈ l.signers ↔ j ∈ js := List.mem_toFinset
  have fits {v : View p} (hv : v.list = l) (len : (v.steps.map (·.2)).sum ≤ 1) : Fits ∅ C' (jobOn key W.desk V l 1 c) v ε :=
    ⟨ok.ok.profile, hR, ok.sub, ok.card, by rw [Sums.Ready, hv]; exact ⟨hS, ⟨rfl, fun _ _ => by simp only [jobOn, values]; split_ifs <;> simp⟩,
      by simp [l, oneList, Listing.items], len⟩⟩
  refine ends_then (collect_ends (I := Kept W V) (A := fun j s => Joined s.2.1 j) (B := fun j s => Stands s.2.1 j 0 { view := { list := l } })
    (val := fun j => term C' (W.desk.setting []) (values key V) 0 0 j (.list l) l.signers +
      ∑ i ∈ l.signers.erase j, signed j i (G.table (.pads (.list l)) s(j, i))) nd (fun j hj ⟨F', W', V'⟩ k did => ?_)
    ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩ did) fun κ F₁ W₁ V₁ ⟨e₁, k₁, s₁⟩ => ?_
  · have may := may_list ok three hS (mem.2 hj) msg (k.2.2.2.1.trans h.took) did
    refine on_list (k.2.2.1.trans h.keyed) may.1 may.2 fun _ W'' m u hu => ends_pure ⟨?_, m.kept k (.refl _), m.stands.1,
      fun i hi => ⟨m.joined hi, m.stands.2 i hi _⟩⟩
    replace hu := send_base hu
    rw [show W'.desk.setting = _ from k.2.1, values_same k.1] at hu
    rw [(PMF.mem_support_pure_iff _ _).1 hu]
    simp only [coinOf, Label.gather, sdiff_empty]
    exact add_zero _
  have toss : invFun X.R.enc (∑ j ∈ l.signers, κ j) = V.coins l.coin := by
    have big : #C' < #l.signers := by have := hR.majority; have := ok.card; omega
    have k (x y) := (Points.shares_fill (π := X.R.ptsK) hR.zero.1 Set.univ C' x y).interpolate (Set.subset_univ _) big
    rw [sum_congr rfl fun j hj => e₁ j (mem.1 hj), sum_add_distrib, SeedEngine.Proof.Pad.sum_signed, add_zero]
    refine (congrArg _ (Prod.ext ?_ ?_)).trans (leftInverse_invFun hR.enc _) <;> simp [term, Prod.fst_sum, Prod.snd_sum, k, values]
  rw [toss]
  refine ends_then (round_ends (o := { view := { list := l } }) (v := ⟨l, V.coins l.coin, [([], 1)]⟩) nd h.keyed rfl hc (by simp [l, oneList]) rfl rfl k₁
    fun j hj => s₁ j (.inl hj)) fun m F₂ W₂ V₂ ⟨e₂, k₂, s₂⟩ => ?_
  have num (v : View p) (hv : v.list = l) : (∑ j ∈ l.signers, (m j).1).2.1 0 = (jobOn key W.desk V l 1 c).number v 0 := by
    have f := fits (v := ⟨l, V.coins l.coin, [([], 1)]⟩) rfl (by simp)
    have e := congrArg (fun m : Terms X.R => m.2.1 0) ((clear_sum _ _ _).symm.trans (clear_eq (cut := id) (g := G.table) f))
    have mk : Masked (⟨l, V.coins l.coin, [([], 1)]⟩ : View p) 0 := by simp [Masked, done]
    simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, Job.total, Notes.total, Fin.val_zero, if_pos mk,
      Pi.zero_apply, add_zero] at e
    rw [Sums.notes_mask _ {} f.ready.2.2.1 (by simp [l, oneList])] at e
    rw [sum_congr rfl fun j hj => congrArg Prod.fst (e₂ j (mem.1 hj))]
    exact e.trans (by simp only [Job.number, position, hv])
  generalize (∑ j ∈ l.signers, (m j).1).2.1 0 = D at num
  refine ends_then (round_ends (o := ⟨⟨l, V.coins l.coin, [([], 1)]⟩, [c], 0⟩) (v := release l (V.coins l.coin) 1 [D] 0) nd h.keyed rfl hc
    (by simp [l, oneList]) (by simp [release]) rfl k₂ s₂) fun m' F₃ W₃ V₃ ⟨e₃, k₃, s₃⟩ => ends_pure ⟨⟨_, _, rfl⟩, k₃, fun j hj => ⟨s₃ j hj, ?_⟩⟩
  have keys := named_true (cut := id) (g := G.table) (fits (v := release l (V.coins l.coin) 1 [D] 0) rfl (by simp [release])) one_pos
    (fun i hi => by obtain rfl : i = 0 := by omega
                    exact num _ rfl) 0 j (by simpa [release] using mem.2 hj)
  rw [clear_sum] at keys
  dsimp only
  rw [sum_congr rfl fun j hj => congrArg Prod.fst (e₃ j (mem.1 hj))]
  refine keys.trans ?_
  have e := chain_eq (J := jobOn key W.desk V l 1 c) (C' := C') (l := l) (toss := V.coins l.coin) (D := [D]) (more := 0) one_pos
    (drawn G.table (release l (V.coins l.coin) 1 [D] 0)) 0 j
  exact (congrArg _ e).trans e.symm

end RobustTables.Witness.Controls
