import Refine.Freshet.Proof.Game.ForgedEuf
/-! # A noted forgery is a forgery against an identity key -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}
variable {α β : Type}

section Fixed
omit [Lock]
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fix_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => Common.fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fix_map (f : α → β) (p : Prog Z V α) : Common.fixed g (f <$> p) = (Common.fixed g p).map f := fix_bind g p _
theorem fix_pure (a : α) : Common.fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
theorem fix_sample (l : PMF α) : Common.fixed g (sample l : Prog Z V α) = l := PMF.bind_pure l
theorem fix_each {n : ℕ} (f : Fin n → Prog Z V α) : Common.fixed g (each n f) = each n fun i => Common.fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, fix_bind, ih, fix_pure]; rfl
end Fixed
theorem whole_map (p : Views.O Y.St α) (E : α → Prop) :
    whole (E <$> p) = mean ((Env.random Views.Point.law).law p) fun e => ind (E e) := by
  rw [whole_eq_lazy, ← Env.law_random, Env.law_map, ← mean_ind_true, mean_map]
theorem whole_mono {p q : Views.O Y.St Prop} (h : ∀ g, mean (Common.fixed g p) ind ≤ mean (Common.fixed g q) ind) :
    whole p ≤ whole q := lintegral_mono fun g => by simpa only [mean_ind_true] using h g

variable (C : Calls Y) (g : Y.Table) (i : Party Y) (sk : Y.K.SK) (a : Rho × Mat) (k : Pairs Y)
/-- Each run of p over the table g, from the log l, ends in P. -/
def Ends (p : Below Y α) (l : Log) (P : α → Log → Prop) : Prop :=
  ∀ m, ∀ r ∈ (Common.fixed g (p.serve (logged i sk a k) (m, l))).support, P r.1 r.2.2
variable {g i sk a k} {l : Log}
theorem Ends.pure {P : α → Log → Prop} {x : α} (h : P x l) : Ends g i sk a k (pure x) l P := by
  intro m r hr
  rw [serve_pure, fix_pure, PMF.mem_support_pure_iff] at hr
  exact hr ▸ h
theorem Ends.bind {P : α → Log → Prop} {P' : β → Log → Prop} {p : Below Y α} {f : α → Below Y β} (h : Ends g i sk a k p l P)
    (h' : ∀ x l, P x l → Ends g i sk a k (f x) l P') : Ends g i sk a k (p >>= f) l P' := by
  intro m r hr
  rw [serve_seq, fix_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨x, hx, hr⟩ := hr
  exact h' _ _ (h m x hx) x.2.1 r hr
theorem Ends.map {P : β → Log → Prop} {p : Below Y α} {f : α → β} (h : Ends g i sk a k p l fun x => P (f x)) :
    Ends g i sk a k (f <$> p) l P := h.bind fun _ _ e => .pure e
theorem Ends.mono {P P' : α → Log → Prop} {p : Below Y α} (h : Ends g i sk a k p l P) (h' : ∀ x l, P x l → P' x l) :
    Ends g i sk a k p l P' := fun m r hr => h' _ _ (h m r hr)
theorem Ends.ask (y : Views.Move Y.St) : Ends g i sk a k (ask y) l fun _ l' => l' = l := by
  intro m r hr
  rw [Code.ask, serve_call, logged, fix_map, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, rfl⟩ := hr
  rfl
/-- A program that has nobody sign leaves the log. -/
theorem Ends.quiet {p : Below Y α} (h : p.Calls Sum.isRight 0) : Ends g i sk a k p l fun _ l' => l' = l := by
  induction p using Prog.induction_do with
  | hp x => exact .pure rfl
  | hs β q f ih =>
    intro m r hr
    obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih x (h x) m r hr
  | hc x f ih =>
    rcases x with y | y
    · exact (Ends.ask y).bind fun v _ e => e ▸ ih v (h.2 v)
    · exact absurd h.1 (by simp)
theorem Ends.after {P : β → Log → Prop} {p : Below Y α} {f : α → Below Y β} (h : p.Calls Sum.isRight 0)
    (h' : ∀ x, Ends g i sk a k (f x) l P) : Ends g i sk a k (p >>= f) l P := (Ends.quiet h).bind fun x _ e => e ▸ h' x
theorem Ends.each {n : ℕ} {f : Fin n → Below Y α} {Q : Fin n → α → Prop}
    (h : ∀ j, Ends g i sk a k (f j) l fun x l' => l' = l ∧ Q j x) :
    Ends g i sk a k (each n f) l fun v l' => l' = l ∧ ∀ j, Q j (v j) := by
  induction n with
  | zero => exact .pure ⟨rfl, fun j => j.elim0⟩
  | succ n ih =>
    rw [each_succ]
    refine (h 0).bind fun x l' e => ?_
    rw [e.1]
    exact (ih fun j => h j.succ).bind fun v _ e' => .pure ⟨e'.1, fun j => Fin.cases e.2 e'.2 j⟩
theorem Ends.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Below Y (R x × σ)} {I : σ → Log → Prop}
    (hh : ∀ x s l, I s l → Ends g i sk a k (h x s) l fun r => I r.2) (p : Prog Q R α) {s : σ} (hs : I s l) :
    Ends g i sk a k (p.serve h s) l fun r => I r.2 := by
  induction p using Prog.induction_do generalizing s l with
  | hp x => exact .pure hs
  | hs β q f ih =>
    intro m r hr
    obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih x hs m r hr
  | hc x f ih => rw [serve_seq, serve_call]; exact (hh x s l hs).bind fun r _ e => ih r.1 e
theorem logged_viaH (p : P α) (u) : Common.fixed g ((p.via askH).serve (logged i sk a k) u) =
    (Common.fixed g (onH p : Views.O Y.St α)).map (·, u) := by
  unfold onH
  induction p with
  | ret x => exact (PMF.pure_map (·, u) x).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x f ih => exact ih _
theorem Ends.check (pk b σ : Bytes) : Ends g i sk a k ((Y.K.check a pk b σ).via askH) l
    fun x l' => l' = l ∧ (x → (C.O g a).verify 65 pk b σ = true) := by
  intro m r hr
  rw [logged_viaH, C.verify, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  exact hr ▸ ⟨rfl, id⟩

/-- The members hold the honest keys, the notes hold what party i has signed, and a noted forgery passes on a new string. -/
def Fine (g : Y.Table) (i : Party Y) (a : Rho × Mat) (pub : Party Y → Bytes) (t : Notes Y) (l : Log) : Prop :=
  (∀ m ∈ t.members, ∀ j ∉ Y.C, keyAt m.keys j = pub j) ∧ (∀ b ∈ l.map Prod.fst, (i, b) ∈ t.signed) ∧
    ∀ f ∈ t.forged, (C.O g a).verify 65 (pub f.1) f.2.1 f.2.2 = true ∧ (f.1, f.2.1) ∉ t.signed
variable {C} {pub : Party Y → Bytes} {t : Notes Y}
theorem Ends.askSign (h : Fine C g i a pub t l) (hf : t.forged = none) (j b reply) :
    Ends g i sk a k (askSign j b reply t) l fun r => Fine C g i a pub r.2 := by
  refine Ends.map fun m r hr => ⟨h.1, fun b' hb => ?_, fun f e => by simp [hf] at e⟩
  rw [serve_call, logged] at hr
  split at hr <;> (rw [fix_map, PMF.mem_support_map_iff] at hr; obtain ⟨σ, -, rfl⟩ := hr)
  · rename_i e
    rcases List.mem_cons.1 hb with rfl | hb
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.2.1 _ hb)
  · exact List.mem_cons_of_mem _ (h.2.1 _ hb)
theorem Ends.verifyAll (h : Fine C g i a pub t l) {m : Members} (hm : t.members = some m) (list who body) :
    Ends g i sk a k (verifyAll a m list who body t) l fun r => Fine C g i a pub r.2 := by
  refine (Ends.each (Q := fun j x => j.val + 1 ∈ who → x → (C.O g a).verify 65 (keyAt m.keys j) (stringOf m j (body j))
    (signature Y.s list (who.idxOf (j.val + 1))) = true) fun j => ?_).bind fun ok _ e => .pure ⟨h.1, e.1 ▸ h.2.1, fun f hf => ?_⟩
  · split
    · exact (Ends.check C _ _ _).mono fun x _ e => ⟨e.1, fun _ => e.2⟩
    · exact .pure ⟨rfl, fun c => absurd c ‹_›⟩
  · obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 hf
    have hj := List.find?_some (Option.mem_def.1 hj)
    rw [decide_eq_true_eq] at hj
    exact ⟨h.1 m hm j hj.1 ▸ e.2 j hj.2.1 hj.2.2.1, hj.2.2.2⟩
theorem Ends.cast (h : Fine C g i a pub t l) (j n final p M v) {first : Below Y (Option Bytes)} (hq : first.Calls Sum.isRight 0)
    {send : Bytes → Notes Y → Below Y (Said × Notes Y)} (hs : ∀ vote t', Fine C g i a pub t' l → t'.forged = t.forged →
      Ends g i sk a k (send vote t') l fun r => Fine C g i a pub r.2) :
    Ends g i sk a k (cast j n final p M v t first send) l fun r => Fine C g i a pub r.2 := by
  unfold Code.cast
  split
  · exact .pure h
  · split
    · split
      · exact hs _ _ h rfl
      · exact .pure h
    · split
      · exact .pure h
      · exact .after hq fun _ => hs _ _ h rfl
theorem quiet_ask (y : Views.Move Y.St) : (ask y).Calls Sum.isRight 0 := Prog.Calls.call_zero rfl 0
theorem running (h : ¬ t.Stopped) : t.forged = none := by
  simpa using fun e => h (.inl e)
theorem Ends.relay (base : Oracles) (y : Move Y) (h : Fine C g i a pub t l) :
    Ends g i sk a k (relay base a pub y t) l fun r => Fine C g i a pub r.2 := by
  have still {α : Type} {p : Below Y α} {f : α → y.Reply × Notes Y} (hp : p.Calls Sum.isRight 0)
      (hf : ∀ x, Fine C g i a pub (f x).2 l) : Ends g i sk a k (f <$> p) l fun r => Fine C g i a pub r.2 :=
    .map ((Ends.quiet hp).mono fun x _ e => e ▸ hf x)
  have hH (b : Bytes) : (askH (Y := Y) b).Calls Sum.isRight 0 := quiet_ask _
  have hE {n : ℕ} {α : Type} {f : Fin n → Below Y α} (hf : ∀ j, (f j).Calls Sum.isRight 0) :
      (Common.each n f).Calls Sum.isRight 0 := Prog.Calls.each hf
  cases y with
  | point z => cases z <;> exact still (quiet_ask _) fun _ => h
  | key κ r o => exact still (quiet_ask _) fun x => by cases x <;> exact h
  | nonces κ r => exact still (quiet_ask _) fun x => by cases x <;> exact h
  | deal v ψ => exact still (quiet_ask _) fun _ => h
  | enrol keys =>
    refine .pure ?_
    split
    · rename_i c
      split
      · rename_i m e
        refine ⟨fun m' hm => ?_, h.2⟩
        obtain rfl : m = m' := Option.some.inj hm
        have : m.keys = bytes keys.val := by
          unfold newMembers at e; split_ifs at e; cases e; rfl
        exact this ▸ c.2.2
      · exact h
    · exact h
  | hold j b o =>
    simp only [Code.relay]
    split
    · split
      · rename_i c
        split
        · exact .pure h
        · split
          · exact .after (quiet_ask _) fun _ => .after (hE fun _ => quiet_ask _) fun _ => .askSign (by exact h) (by exact running c.1) _ _ _
          · exact .pure h
      · exact .pure h
    · exact .pure h
  | notarize j M =>
    simp only [Code.relay]
    split
    · split
      · rename_i c
        split
        · exact .pure h
        · exact .after (quiet_ask _) fun _ => .after (quiet_ask _) fun _ => .cast h _ _ _ _ _ _ (quiet_ask _).map fun _ _ h' e =>
            .askSign h' (e.trans (running c.1)) _ _ _
      · exact .pure h
    · exact .pure h
  | finalize j M b =>
    simp only [Code.relay]
    split
    · rename_i hm _
      split
      · split
        · refine .after (quiet_ask _) fun _ => .after (hE fun _ => quiet_ask _) fun _ =>
            (Ends.verifyAll h hm _ _ _).bind fun r l h => ?_
          split_ifs
          rotate_left 2
          · split
            · exact .pure h
            · exact .after (quiet_ask _) fun _ => .after (Prog.Calls.digest hH ..) fun _ =>
                .after (Prog.Calls.challengeOf hH ..) fun _ => .cast h _ _ _ _ _ _ (quiet_ask _).map fun _ _ h' _ => .pure h'
          all_goals exact .pure h
        · exact .pure h
      · exact .pure h
    · exact .pure h
  | pass j final view =>
    refine .pure ?_
    split
    · split
      · exact h
      · split
        · exact h
        · split <;> exact h
    · exact h
  | other j b =>
    simp only [Code.relay]
    split
    · rename_i c; exact .askSign h (running c.1) _ _ _
    · exact .pure h
theorem Ends.run (base : Oracles) (A : Adversary Y) :
    Ends g i sk a k (run base a pub A) [] fun r => Fine C g i a pub r.2 := by
  refine (Ends.serve (I := Fine C g i a pub) (fun y _ _ h => .relay base y h) _
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩).bind fun r l h => ?_
  obtain ⟨o, t⟩ := r
  dsimp only
  split
  · rename_i hm _
    split
    · exact .pure h
    · exact .map (.verifyAll h hm _ _ _)
  · exact .pure h

theorem forged_at (C : Calls Y) (A : Adversary Y) (i : Party Y) (g : Y.Table) :
    mean (Common.fixed g ((fun e => e.t.forged.map (·.1) = some i ∧ ¬ e.Seeded) <$> played C.base A)) ind ≤
      mean (Common.fixed g (eufGame C.base A i)) ind := by
  simp only [eufGame, played, fix_map, fix_bind, fix_sample, fix_each, fix_pure, mean_map, mean_bind, mean_pure]
  rw [mean_comm (Common.fixed g (onH Y.K.keygen))]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ i]
  refine mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_
  have pub : (fun j => (update k i k₀ j).1) = update (fun j => (k j).1) i k₀.1 := funext fun j => by
    by_cases e : j = i
    · subst e; simp
    · simp [e]
  rw [← logged_fst i a k k₀ _ (.empty, []), fix_map, mean_map, pub]
  refine mean_mono _ fun r hr => ?_
  have fine := Ends.run (C := C) C.base A _ r hr
  by_cases u : r.1.2.forged.map (·.1) = some i ∧ ¬ ∃ j, fix 32 (update k i k₀ j).1 = a.1
  · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 u.1
    have e : Y.K.verify k₀.1 = Y.K.check a k₀.1 := (if_neg fun c => u.2 ⟨f.1, by simpa using c⟩).symm
    have := fine.2.2 f hf
    rw [e, C.verify, mean_pure, hf]
    exact ind_mono fun _ => ⟨by simpa using this.1, fun c => this.2 (fine.2.1 _ c)⟩
  · exact (ind_neg u).le.trans zero_le

theorem forged_le (C : Calls Y) (A : Adversary Y) :
    whole ((fun e => e.t.forged.isSome ∧ ¬ e.Seeded) <$> played C.base A) ≤
      .ofReal (∑ i, Y.K.scheme.euf World.rom.env (toForger C.base A i)) := by
  refine le_trans ?_ (ENNReal.ofReal_sum_of_nonneg fun i _ => Env.pr_nonneg _ _).ge
  rw [whole_map]
  refine (mean_ind_mono _ (E' := fun e => ∃ i ∈ Finset.univ, e.t.forged.map (·.1) = some i ∧ ¬ e.Seeded) fun e _ h => ?_).trans
    (le_trans (by exact mean_ind_exists_le ..) (Finset.sum_le_sum fun i _ => ?_))
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h.1
    exact ⟨f.1, Finset.mem_univ _, by rw [hf]; rfl, h.2⟩
  · refine le_trans ?_ (congrArg ENNReal.ofReal (euf_eq C.base A i)).ge
    rw [← whole_map, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← whole_eq_lazy]
    exact whole_mono (forged_at C A i)

end Refine.Freshet.Code
