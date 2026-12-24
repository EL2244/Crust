import Glaze.Finer.Game.Proof.Generated.PlantAgreesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesEffects` for cells of 11 bits and more signers.
/-! # Calls in order: what each call does -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ} {m m' m'' : Mach Γ R}

theorem Frame.refl (m : Mach Γ R) : Frame m m := ⟨fun _ _ h => h, _, _, _, _, rfl, fun _ _ => Iff.rfl, rfl⟩
theorem Frame.trans (a : Frame m m') (b : Frame m' m'') : Frame m m'' := by
  obtain ⟨t, T, B, s, k, hb, hk, rfl⟩ := a
  obtain ⟨t', T', B', s', k', hb', hk', rfl⟩ := b
  exact ⟨fun z a h => t' z a (t z a h), T', B', s', k', hb'.trans hb, fun i x => (hk' i x).trans (hk i x), rfl⟩
theorem Frame.stop (a : Frame m m') : m'.stop = m.stop := by obtain ⟨-, T, B, s, k, -, -, rfl⟩ := a; rfl
theorem Still.refl (m : Mach Γ R) : Still m m := ⟨.refl m, rfl⟩
theorem Still.trans (a : Still m m') (b : Still m' m'') : Still m m'' := ⟨a.1.trans b.1, b.2.trans a.2⟩
theorem halt_eq {A : Prop} (h : A) : m.halt (¬ A) = m := by
  have e : (m.stop ∨ ¬ A) = m.stop := propext ⟨fun o => o.resolve_right (not_not.2 h), .inl⟩
  unfold Mach.halt; rw [e]

/-! ## Programs whose calls are all of one kind -/
section
variable {Q Q' α β σ : Type} {V : Q → Type} {V' : Q' → Type} {ok : Q → Prop}
def Only (ok : Q → Prop) : Prog Q V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only ok (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok (k r)
namespace Only
theorem pure (a : α) : Only ok (Pure.pure a : Prog Q V α) := trivial
theorem call {x : Q} (h : ok x) : Only ok (Common.call x : Prog Q V _) := ⟨h, fun _ => trivial⟩
theorem sample (p : PMF α) : Only ok (Common.sample p : Prog Q V α) := fun _ => trivial
theorem bind {c : Prog Q V α} {f : α → Prog Q V β} (h : Only ok c) (hf : ∀ a, Only ok (f a)) : Only ok (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem map {c : Prog Q V α} (f : α → β) (h : Only ok c) : Only ok (f <$> c) := h.bind fun _ => trivial
theorem ite {c : Prop} [Decidable c] {a b : Prog Q V α} (ha : Only ok a) (hb : Only ok b) : Only ok (if c then a else b) := by
  split <;> assumption
theorem elim {o : Option β} {a : Prog Q V α} {f : β → Prog Q V α} (ha : Only ok a) (hf : ∀ x, Only ok (f x)) : Only ok (o.elim a f) := by
  cases o; exacts [ha, hf _]
theorem each {k : ℕ} {f : Fin k → Prog Q V α} (h : ∀ j, Only ok (f j)) : Only ok (Common.each k f) := by
  induction k with
  | zero => trivial
  | succ k ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => trivial
theorem across {ι : Type} [Fintype ι] {f : ι → Prog Q V α} (h : ∀ j, Only ok (f j)) : Only ok (Generated.across f) :=
  map _ (each fun _ => h _)
theorem via {g : (x : Q') → Prog Q V (V' x)} (h : ∀ x, Only ok (g x)) (c : Prog Q' V' α) : Only ok (c.via g) := by
  induction c with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact (h x).bind ih
theorem keeps {I : σ → Prop} {g : (x : Q) → σ → Prog Q' V' (V x × σ)} (hg : ∀ x s, ok x → I s → Leaves (fun r => I r.2) (g x s))
    {c : Prog Q V α} (hc : Only ok c) {s : σ} (h : I s) : Leaves (fun r => I r.2) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (hc b) h
  | ask x k ih => exact lv_bind (hg x s hc.1 h) fun r hr => ih r.1 (hc.2 _) hr
end Only
end

/-! ## The calls below a party -/
theorem read_spec (m : Mach Γ R) (z : Ora₅ Γ.ρ) : Leaves (fun r => Frame m r.2 ∧ r.2.table z = some r.1) (m.read z) := by
  unfold Mach.read
  rcases e : m.table z with _ | a
  · refine lv_map fun a => ⟨⟨fun y b h => ?_, _, _, _, _, rfl, fun _ _ => Iff.rfl, rfl⟩, update_self z (some a) m.table⟩
    have : y ≠ z := fun c => by subst c; simp [e] at h
    exact (update_of_ne this (some a) m.table).trans h
  · exact ⟨.refl m, e⟩
theorem board_signed {Q : Type} {V : Q → Type} (bad c) (x : Ask₅ Γ) (z : Board Γ) (h : ∀ y, x ≠ .sign y) :
    Leaves (fun r => r.2.signed = z.signed) (board (Q := Q) (R := V) bad c x z) := by
  cases x with
  | sign y => exact (h y rfl).elim
  | check l y => exact rfl
  | send v U l s => show _ = _; split <;> rfl
  | read v U => exact rfl
  | mask v l => cases c; exacts [rfl, lv_map (lv_all _ fun _ => rfl)]
  | coins y a => exact lv_ite (fun _ => lv_map (lv_all _ fun _ => rfl)) fun _ => lv_map (lv_all _ fun _ => rfl)
theorem ask_still (m : Mach Γ R) (c) (x : Ask₅ Γ) (h : ∀ y, x ≠ .sign y) : Leaves (fun r => Still m r.2) (m.ask C c x) :=
  lv_map (lv_mono (board_signed _ c x _ h) fun _ e => ⟨⟨fun _ _ a => a, _, _, _, _, e, fun _ _ => Iff.rfl, rfl⟩, rfl⟩)
theorem low_ora (i v z) (m : Mach Γ R) : low C 1 i v (.inl (.inr z)) m = m.read z := by
  cases z <;> simp [low]
/-- The call signs nothing. -/
def Unsigned (y : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) : Prop := ∀ x, y ≠ .inr (.sign x)
/-- The call signs nothing and reads no oracle of key generation. -/
def Idle (y : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) : Prop := Unsigned y ∧ ∀ z, y ≠ .inl (.inr z)
theorem low_still (i v y) (m : Mach Γ R) (h : Idle y) : Leaves (fun r => Still m r.2) (low C 1 i v y m) := by
  rcases y with (z | z) | x
  · exact lv_map (lv_all _ fun _ => .refl m)
  · exact (h.2 z rfl).elim
  · exact ask_still m _ x fun y e => h.1 y (e ▸ rfl)
theorem low_frame (i v y) (m : Mach Γ R) (h : Unsigned y) : Leaves (fun r => Frame m r.2) (low C 1 i v y m) := by
  rcases y with (z | z) | x
  · exact lv_map (lv_all _ fun _ => .refl m)
  · rw [low_ora]; exact lv_mono (read_spec m z) fun _ a => a.1
  · exact lv_mono (ask_still m _ x fun y e => h y (e ▸ rfl)) fun _ a => a.1
theorem read_stop (z) (h : m.stop) : Leaves (fun r => r.2.stop) (m.read z) := lv_mono (read_spec m z) fun _ a => a.1.stop ▸ h
theorem low_stop (i v y) (m : Mach Γ R) (h : m.stop) : Leaves (fun r => r.2.stop) (low C 1 i v y m) := by
  rcases y with (z | z) | x
  · exact lv_map (lv_all _ fun _ => h)
  · rw [low_ora]; exact read_stop z h
  · exact lv_map (lv_all _ fun _ => h)
variable {α : Type} {p : Calls₅ Γ α} {i : Party Γ.ρ} {run : ℕ} {v : Entries Γ.ρ}
theorem serve_frame (h : Only Unsigned p) (m : Mach Γ R) : Leaves (fun r => Frame m r.2) (p.serve (low C 1 i v) m) :=
  Only.keeps (I := Frame m) (fun y s a f => lv_mono (low_frame i v y s a) fun _ b => f.trans b) h (.refl m)
theorem serve_idle (h : Only Idle p) (m : Mach Γ R) : Leaves (fun r => Still m r.2) (p.serve (low C 1 i v) m) :=
  Only.keeps (I := Still m) (fun y s a f => lv_mono (low_still i v y s a) fun _ b => f.trans b) h (.refl m)
/-- Facts on the table that each pass of a loop leaves hold after the loop. -/
theorem serve_each {k : ℕ} {f : Fin k → Calls₅ Γ α} {F : Fin k → α → Mach Γ R → Prop} (mono : ∀ j a m m', F j a m → Frame m m' → F j a m')
    (h : ∀ j m, Leaves (fun r => Frame m r.2 ∧ F j r.1 r.2) ((f j).serve (low C 1 i v) m)) (m : Mach Γ R) :
    Leaves (fun r => Frame m r.2 ∧ ∀ j, F j (r.1 j) r.2) ((each k f).serve (low C 1 i v) m) := by
  induction k generalizing m with
  | zero => exact ⟨.refl m, fun j => j.elim0⟩
  | succ k ih =>
    rw [each_succ, serve_seq]
    refine lv_bind (h 0 m) fun a ha => ?_
    rw [serve_seq]
    refine lv_bind (ih (F := fun j => F j.succ) (fun j => mono j.succ) (fun j => h j.succ) a.2) fun b hb => ⟨ha.1.trans hb.1, fun j => ?_⟩
    exact Fin.cases (mono _ _ _ _ ha.2 hb.1) hb.2 j
theorem unsigned_ora (z : Ora₅ Γ.ρ) : Only Unsigned (ora₅ (Γ := Γ) z) := Only.call fun _ e => nomatch e
/-- Secrets and keys are written back. -/
theorem Frame.back (f : Frame m m') (s) {k : Loaded Γ} (hk : ∀ x, k x = none ↔ m.keys i x = none) :
    Frame m { m' with secrets := s, keys := update m'.keys i k } := by
  obtain ⟨t, T, B, s', k', hb, hk', rfl⟩ := f
  refine ⟨t, T, B, s, update k' i k, hb, fun j x => ?_, rfl⟩
  by_cases e : j = i
  · subst e; rw [update_self]; exact hk x
  · rw [update_of_ne e]; exact hk' j x
theorem code_frame {x : Op₅ Γ} (h : Only Unsigned (operate₅ test i run x (m.secrets (i, run), m.keys i)))
    (k : Leaves (fun r => ∀ y, r.2.2 y = none ↔ m.keys i y = none) (operate₅ test i run x (m.secrets (i, run), m.keys i))) :
    Leaves (fun r => Frame m r.2) (byCode test C 1 i run v x m) :=
  lv_map (lv_mono (lv_and (serve_frame h m) (lv_serve k _ m)) fun _ a => a.1.back _ a.2)
theorem code_still {x : Op₅ Γ} (h : Only Idle (operate₅ test i run x (m.secrets (i, run), m.keys i)))
    (k : Leaves (fun r => ∀ y, r.2.2 y = none ↔ m.keys i y = none) (operate₅ test i run x (m.secrets (i, run), m.keys i))) :
    Leaves (fun r => Still m r.2) (byCode test C 1 i run v x m) :=
  lv_map (lv_mono (lv_and (serve_idle h m) (lv_serve k _ m)) fun _ a => ⟨a.1.1.back _ a.2, a.1.2⟩)
theorem code_stop (x : Op₅ Γ) (h : m.stop) : Leaves (fun r => r.2.stop) (byCode test C 1 i run v x m) :=
  lv_map (lv_keeps (I := fun m : Mach Γ R => m.stop) (low_stop i v) _ h)
theorem numbering_one (v) (m : Mach Γ R) : numbering C 1 X v m = pure (numberAt C v m) := by
  unfold numbering numberAt
  split
  · simp
  · rfl

/-! ## The operations -/
theorem code_pure {x : Op₅ Γ} {a : x.Ans} {k} (e : operate₅ test i run x (m.secrets (i, run), m.keys i) = pure (a, m.secrets (i, run), k)) :
    byCode test C 1 i run v x m = pure (a, { m with keys := update m.keys i k }) := by
  rw [byCode, e, serve_pure, map_pure]; simp only [update_eq_self]
theorem code_sign (x) : byCode test C 1 i run v (.sign x) m = pure ((), signing m i x) := by
  show Prog.ret ((), { signing m i x with secrets := update m.secrets (i, run) (m.secrets (i, run)), keys := update m.keys i (m.keys i) }) = _
  simp only [update_eq_self]; rfl
theorem code_check (l x) : byCode test C 1 i run v (.check l x) m = pure (x ∈ m.board.signed l, m) := by
  show Prog.ret (x ∈ m.board.signed l, { m with secrets := update m.secrets (i, run) (m.secrets (i, run)), keys := update m.keys i (m.keys i) }) = _
  simp only [update_eq_self]; rfl
theorem code_toss : Leaves (fun r => Frame m r.2) (byCode test C 1 i run v .toss m) :=
  code_frame ((Only.sample _).bind fun _ => (unsigned_ora _).map _) (lv_seq _ fun _ => lv_map (lv_all _ fun _ _ => Iff.rfl))
theorem code_deal (u) : Leaves (fun r => Still m r.2) (byCode test C 1 i run v (.deal u) m) :=
  code_still ((Only.sample _).bind fun _ => (Only.across fun ⟨_, _⟩ =>
    Only.ite (Only.call ⟨fun _ e => (nomatch e), fun _ e => nomatch e⟩) (Only.pure _)).bind fun _ => Only.pure _)
    (lv_seq _ fun _ => lv_seq _ fun _ => fun _ => Iff.rfl)
theorem code_session (x y) : Leaves (fun r => Still m r.2) (byCode test C 1 i run v (.session x y) m) := by
  refine code_still (Only.elim (Only.pure _) fun z => Only.map _ (Only.via (fun c => ?_) _)) ?_
  · cases c <;> exact Only.call ⟨fun _ e => (nomatch e), fun _ e => nomatch e⟩
  · show Leaves _ ((m.keys i x).elim _ _)
    rcases e : m.keys i x with _ | z
    · exact fun _ => Iff.rfl
    · refine lv_map (lv_all _ fun r y => ?_)
      by_cases c : y = x
      · subst c; simp [e]
      · simp [update_of_ne c]
theorem unsigned_ask {x : Ask₅ Γ} (h : ∀ y, x ≠ .sign y) : Only Unsigned (ask₅ x) := Only.call fun y e => h y (Sum.inr.inj e)
theorem code_commit (t salt A) : Leaves (fun r => Frame m r.2) (byCode test C 1 i run v (.commit t salt A) m) := by
  refine code_frame ?_ (lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ =>
    lv_map (lv_all _ fun _ _ => Iff.rfl))
  rw [operate₅]
  refine Only.bind (Only.across fun U => Only.elim (Only.pure _) fun x => unsigned_ora (.piece x salt U)) fun p => ?_
  refine Only.bind (Only.across fun G => Only.ite (Only.pure _) ?_) fun e => ?_
  · exact Only.bind (unsigned_ora (.noiseKey G _)) fun x => Only.map _ (unsigned_ora (.noise x salt G))
  refine Only.bind (Only.each fun l => unsigned_ora (.pairKey (min i l) (max i l) (among _ {i, l}) salt)) fun pair => ?_
  refine Only.bind (Only.sample _) fun ψ => Only.bind (Only.each fun l => ?_) fun r => Only.bind (Only.sample _) fun s => ?_
  · exact Only.ite (unsigned_ask (x := .mask (t.step 1) l) nofun) (Only.pure _)
  · exact Only.map _ (unsigned_ora (.commit i t _ s))
theorem code_digests (u) : Leaves (fun r => Frame m r.2 ∧ ∀ d' ∈ r.1, ∀ U : PieceSet Γ.ρ, i ∉ U.1 →
    ∃ x, (r.2.secrets (i, run)).seeds U = some x ∧ r.2.table (.digest u U x) = some (d' U)) (byCode test C 1 i run v (.digests u) m) := by
  refine lv_map ?_
  rw [operate₅, serve_seq]
  refine lv_bind (serve_frame (Only.across fun U => Only.ite (Only.pure _) (unsigned_ask (x := .read u U) nofun)) m) fun a ha => ?_
  rw [serve_ite]
  refine lv_ite (fun all => ?_) fun _ => ⟨ha.back _ fun _ => Iff.rfl, fun _ e => nomatch e⟩
  rw [serve_map, across, serve_map]
  refine lv_map (lv_map (lv_mono (serve_each (F := fun j d m' => ∀ x ∈ a.1 ((Fintype.equivFin _).symm j),
    m'.table (.digest u ((Fintype.equivFin _).symm j) x) = some d) (fun j d m₁ m₂ h f x hx => f.1 _ _ (h x hx)) (fun j m₁ => ?_) a.2)
    fun r hr => ⟨(ha.trans hr.1).back _ fun _ => Iff.rfl, fun d' e U hU => ?_⟩))
  · rcases a.1 ((Fintype.equivFin _).symm j) with _ | x
    · exact ⟨.refl _, fun _ e => nomatch e⟩
    · rw [Option.elim_some, ora₅, serve_call, low_ora]
      exact lv_mono (read_spec m₁ (.digest u _ x)) fun r hr => ⟨hr.1, fun y e => by cases e; exact hr.2⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (all U hU)
    have := hr.2 (Fintype.equivFin _ U) x (by rw [Equiv.symm_apply_apply]; exact hx)
    rw [Equiv.symm_apply_apply] at this
    cases e
    exact ⟨x, by simpa using hx, this⟩

/-! ## All calls -/
theorem after_stop (y : Inner Γ) (a : y.Ans) (m : Mach Γ R) : (m.after y a).stop = m.stop := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> try rfl
  · show (if _ then _ else _ : Mach Γ R).stop = _; split <;> rfl
  · show (if _ then _ else _ : Mach Γ R).stop = _; split <;> rfl
  · cases a <;> rfl
theorem before_stop (y : Inner Γ) (m : Mach Γ R) : (m.before C y).stop = m.stop := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> rfl
theorem numberAt_stop (v) (m : Mach Γ R) : (numberAt C v m).stop = m.stop := by unfold numberAt; split <;> rfl
theorem reply_coin (u) : reply test C X (.act i run (.coin u)) m = pure ((m.secrets (i, run)).coin, numberAt C u
    { m with opened := update m.opened u (update (m.opened u) i (some ((m.secrets (i, run)).coin, (m.secrets (i, run)).seeds))) }) := by
  simp [reply, answer, numbering_one]
theorem reply_open (t) : reply test C X (.act i run (.open t)) m = pure (((m.secrets (i, run)).part, (m.secrets (i, run)).fresh), m) := by
  simp [reply, answer]
/-- The operations that the party's code answers. -/
def coded (x : Op₅ Γ) : Bool := x matches .sign _ | .check .. | .toss | .deal _ | .digests _ | .test _ | .load _ | .session ..
theorem reply_code {x : Op₅ Γ} (h : coded x) :
    reply test C X (.act i run x) m = byCode test C 1 i run (fun _ => {}) x m := by
  cases x <;> first | exact Bool.noConfusion h | rfl
theorem reply_stop (y : Inner Γ) (h : m.stop) : Leaves (fun r => r.2.stop) (reply test C X y m) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact lv_map (lv_all _ fun _ => h)
  · exact read_stop z h
  · exact lv_map (lv_all _ fun _ => h)
  by_cases c : coded x
  · rw [reply_code c]; exact code_stop x h
  cases x with
  | ora z => exact read_stop z h
  | coin u => rw [reply_coin]; refine lv_pure ?_; rwa [numberAt_stop]
  | «open» t => rw [reply_open]; exact h
  | commit t salt A =>
    rw [reply]
    by_cases f : ∃ rho, Found m (t.step 1) (salt, rho, A)
    · rw [dif_pos f]; exact code_stop (.commit t salt A) h
    · rw [dif_neg f]; exact code_stop (.commit t salt A) (Or.inl h)
  | _ => exact (c rfl).elim
theorem effects : Effects test C n Qr R₀ X := fun y m => by
  refine ⟨fun go fits => ?_, fun bad => lv_map ?_⟩
  · have fin {m₁ : Mach Γ R} (f : Frame m m₁) : ¬ m₁.stop := by rwa [f.stop]
    rw [plain, halt_eq fits.1]
    refine lv_map ?_
    simp only [after_stop]
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
    · exact lv_map (lv_all _ fun _ => ⟨go, .refl m⟩)
    · exact lv_mono (read_spec m z) fun r hr => ⟨fin hr.1, hr⟩
    · by_cases s : ∃ u, x = .sign u
      · obtain ⟨u, rfl⟩ := s
        cases c; exacts [⟨go, .refl m⟩, ⟨go, rfl⟩]
      · refine lv_mono (ask_still m c x fun u e => s ⟨u, e⟩) fun r hr => ⟨fin hr.1, ?_⟩
        cases c <;> cases x <;> first | exact hr | exact (s ⟨_, rfl⟩).elim
    cases x with
    | ora z => exact lv_mono (read_spec m z) fun r hr => ⟨fin hr.1, hr⟩
    | sign u => rw [show m.before C _ = m from rfl, reply_code rfl, code_sign]; exact ⟨go, rfl⟩
    | check l u => rw [show m.before C _ = m from rfl, reply_code rfl, code_check]; exact ⟨go, rfl, Iff.rfl⟩
    | toss => rw [show m.before C _ = m from rfl, reply_code rfl]; exact lv_mono code_toss fun r hr => ⟨fin hr, _, hr, rfl⟩
    | deal u => rw [show m.before C _ = m from rfl, reply_code rfl]; exact lv_mono (code_deal u) fun r hr => ⟨fin hr.1, _, hr, rfl⟩
    | digests u =>
      rw [show m.before C _ = m from rfl, reply_code rfl]; exact lv_mono (code_digests u) fun r hr => ⟨fin hr.1, _, hr.1, rfl, hr.2⟩
    | coin u => rw [show m.before C _ = m from rfl, reply_coin]; exact ⟨by rwa [numberAt_stop], _, rfl⟩
    | commit t salt A =>
      have h := fits.2 i run t salt A rfl
      rw [show m.before C _ = m from rfl, reply, dif_pos h]
      exact lv_mono (code_commit t salt A) fun r hr => ⟨by rwa [hr.stop], _, _, h.choose_spec, hr, rfl⟩
    | «open» t => rw [reply_open]; exact ⟨go, rfl⟩
    | test u => rw [show m.before C _ = m from rfl, reply_code rfl, code_pure rfl, update_eq_self]; exact ⟨go, rfl⟩
    | load u => rw [show m.before C _ = m from rfl, reply_code rfl, code_pure rfl]; exact ⟨go, _, rfl⟩
    | session u y =>
      rw [show m.before C _ = m from rfl, reply_code rfl]; exact lv_mono (code_session u y) fun r hr => ⟨fin hr.1, _, hr, rfl⟩
  · simp only [after_stop]
    by_cases s : m.stop ∨ ¬ m.Allows C n Qr R₀ y
    · refine reply_stop y ?_; rwa [before_stop]
    · have a := not_not.1 (not_or.1 s).2
      obtain ⟨i, run, t, salt, A, rfl, h⟩ : ∃ i run t salt A, y = .act i run (.commit t salt A) ∧ ¬ ∃ rho, Found m (t.step 1) (salt, rho, A) := by
        by_contra c
        refine bad.elim (not_or.1 s).1 fun f => f ⟨a, fun i run t salt A e => ?_⟩
        by_contra d; exact c ⟨i, run, t, salt, A, e, d⟩
      rw [halt_eq a, show m.before C _ = m from rfl, reply, dif_neg h]
      exact code_stop (.commit t salt A) (.inr trivial)

end Glaze.Game.Generated.Plant.Order
