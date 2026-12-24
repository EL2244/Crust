import Refine.Freshet.Proof.Carry.Forged.Euf
import Refine.Freshet.Proof.Carry.Model.Count
import Refine.Freshet.Proof.Carry.Joins
/-! # A noted forgery is a forgery against an identity key -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
namespace Keyed
open Euf
open _root_.RangeKeys (leaves_any leaves_bind leaves_map leaves_mono leaves_true)
variable {α β : Type}

/-! ## What the steps on a state with zeros keep -/
section Kept
variable {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t : Kept Y}
/-- The members stay, and a forgery is noted only by a step that has nothing signed. -/
def Keeps (g : Group) (t : Kept Y) (r : Served Y) : Prop := r.2.2.2.2.members = t.members ∧
  (r.2.2.2.2.forged = t.forged ∨ r.2.1 = none ∧ ((∃ list who body, r.2.2.2.2.forged = forgedIn g t list who body) ∨
    ∃ x req, r.2.2.2.2.forged = forgedJoin g t x req))
theorem still {r : Served Y} (h : r.2.2.2.2.members = t.members := by rfl) (h' : r.2.2.2.2.forged = t.forged := by rfl) :
    Leaves (Keeps g t) (pure r : Below Y (Served Y)) := ⟨h, .inl h'⟩
theorem deals_keeps (x req) : Leaves (Keeps g t) (deals g κ l R t x req) := by
  unfold deals
  dsimp only
  split
  · exact still
  · refine leaves_any _ fun r => ?_
    split
    · refine leaves_any _ fun _ => ?_
      split <;> exact still
    · exact still
theorem takes_keeps (x c i front pc) : Leaves (Keeps g t) (takes g κ l R t x c i front pc) := by
  unfold takes
  dsimp only
  split
  · exact still
  · split
    · refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
      split
      · exact leaves_any _ fun _ => leaves_any _ fun _ => still
      · exact still
    · split
      · exact leaves_any _ fun _ => still
      · exact still
theorem shows_keeps (x c tags) : Leaves (Keeps g t) (shows g κ l R t x c tags) := by
  unfold shows
  split
  · exact still
  · exact leaves_any _ fun _ => leaves_any _ fun _ => still
theorem vouches_keeps (x c req columns) : Leaves (Keeps g t) (vouches g κ l R t x c req columns) := by
  unfold vouches
  dsimp only
  split
  · refine leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => ?_
    split
    · split
      · exact still
      · refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
        split
        · exact leaves_any _ fun _ => leaves_any _ fun _ => still
        · exact leaves_any _ fun _ => still
    · exact still
  · exact still
theorem cast_keeps (τ h final p M v first) : Leaves (Keeps g t) (cast g κ l t τ h final p M v first) := by
  unfold Whole.cast
  split
  · exact still
  · dsimp only
    split
    · split <;> exact still
    · exact leaves_map _ fun _ => ⟨rfl, .inl rfl⟩
theorem notarizes_keeps (τ h M) : Leaves (Keeps g t) (notarizes g κ l t τ h M) := by
  unfold notarizes
  split
  · exact still
  · exact leaves_any _ fun _ => leaves_any _ fun _ => cast_keeps _ _ _ _ _ _ _
theorem finalizes_keeps (τ h M b) : Leaves (Keeps g t) (finalizes g κ l t τ h M b) := by
  unfold finalizes
  dsimp only
  refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
  split
  · exact still
  · split
    · rename_i e he
      exact ⟨rfl, .inr ⟨rfl, .inl ⟨_, _, _, he.symm⟩⟩⟩
    · refine leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => ?_
      split
      · exact still
      · exact cast_keeps _ _ _ _ _ _ _
theorem serves_keeps (x c) : Leaves (Keeps g t) (serves g κ l R t x c) := by
  unfold serves
  dsimp only
  split
  · cases e : forgedJoin ..; exacts [deals_keeps _ _, ⟨rfl, .inr ⟨rfl, .inr ⟨_, _, e.symm⟩⟩⟩]
  · exact takes_keeps _ _ _ _ _
  · exact leaves_map _ fun _ => ⟨rfl, .inl rfl⟩
  · exact shows_keeps _ _ _
  · exact still
  · exact leaves_map _ fun _ => ⟨rfl, .inl rfl⟩
  · exact leaves_any _ fun _ => leaves_any _ fun _ => still
  · exact vouches_keeps _ _ _ _
  · exact notarizes_keeps _ _ _
  · exact finalizes_keeps _ _ _ _
  · refine still ?_ ?_ <;> unfold passes <;> split <;> (try split) <;> rfl
  · exact still
end Kept

/-! ## The log of party i -/
variable (i : Party Y) (sk : Y.SK) (a : Rho × Mat) (k : Pairs Y)
/-- Each run of p from the log l ends in P. -/
def Ends (p : Below Y α) (l : Log) (P : α → Log → Prop) : Prop := ∀ m, Leaves (fun r => P r.1 r.2.2) (p.serve (logged i sk a k) (m, l))
variable {i sk a k} {l : Log}
theorem Ends.pure {P : α → Log → Prop} {x : α} (h : P x l) : Ends i sk a k (pure x) l P := fun _ => h
theorem Ends.bind {P : α → Log → Prop} {P' : β → Log → Prop} {p : Below Y α} {f : α → Below Y β} (h : Ends i sk a k p l P)
    (h' : ∀ x l, P x l → Ends i sk a k (f x) l P') : Ends i sk a k (p >>= f) l P' := fun m => by
  rw [serve_seq]; exact leaves_bind (h m) fun r hr => h' _ _ hr r.2.1
theorem Ends.map {P : β → Log → Prop} {p : Below Y α} {f : α → β} (h : Ends i sk a k p l fun x => P (f x)) :
    Ends i sk a k (f <$> p) l P := h.bind fun _ _ e => .pure e
/-- A program that has nobody sign leaves the log. -/
theorem Ends.quiet {Q : α → Prop} {p : Below Y α} (h : p.Calls Sum.isRight 0) (hq : Leaves Q p) :
    Ends i sk a k p l fun x l' => l' = l ∧ Q x := by
  induction p with
  | ret x => exact .pure ⟨rfl, hq⟩
  | draw q f ih => exact fun m x => ih x (h x) (hq x) m
  | ask x f ih =>
    rcases x with y | y
    · intro m
      refine leaves_bind (P := fun r => r.2.2 = l) (leaves_map _ fun _ => rfl) fun r hr => ?_
      obtain ⟨v, m', l'⟩ := r
      cases hr
      exact ih v (h.2 v) (hq v) m'
    · exact absurd h.1 (by simp)
theorem Ends.after {P : β → Log → Prop} {p : Below Y α} {f : α → Below Y β} (h : p.Calls Sum.isRight 0)
    (h' : ∀ x, Ends i sk a k (f x) l P) : Ends i sk a k (p >>= f) l P :=
  (Ends.quiet h (leaves_true _)).bind fun x _ e => e.1 ▸ h' x
theorem Ends.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Below Y (R x × σ)} {I : σ → Log → Prop}
    (hh : ∀ x s l, I s l → Ends i sk a k (h x s) l fun r => I r.2) (p : Prog Q R α) {s : σ} (hs : I s l) :
    Ends i sk a k (p.serve h s) l fun r => I r.2 := by
  induction p generalizing s l with
  | ret x => exact .pure hs
  | draw q f ih => exact fun m x => ih x hs m
  | ask x f ih => exact (hh x s l hs).bind fun r _ e => ih r.1 e
/-- A signature adds its string to the log of its party alone. -/
theorem Ends.askSign (j b) : Ends i sk a k (askSign j b) l fun _ l' => ∀ x ∈ l'.map Prod.fst, x ∈ l.map Prod.fst ∨ (i, x) = (j, b) := by
  intro m
  rw [Whole.askSign, serve_call, logged]
  split
  · rename_i e
    refine leaves_map _ fun _ x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr (e ▸ rfl)
    · exact .inl hx
  · exact leaves_map _ fun _ x hx => .inl hx

/-- The members hold the honest keys, the notes hold what party i has signed, and a noted forgery passes on a new string. -/
def Fine (i : Party Y) (pub : Party Y → Bytes) (t : Kept Y) (l : Log) : Prop :=
  (∀ m ∈ t.members, ∀ j ∉ Y.C, keyAt m.keys j = pub j) ∧ (∀ b ∈ l.map Prod.fst, (i, b) ∈ t.signed) ∧
    ∀ f ∈ t.forged, Y.O.verify 65 (pub f.1) f.2.1 f.2.2 = true ∧ (f.1, f.2.1) ∉ t.signed
variable {pub : Party Y → Bytes} {t : Kept Y}
theorem Fine.forgedIn (h : Fine i pub t l) {m : Members} (hm : t.members = some m) (list who body) :
    ∀ f ∈ forgedIn (Y.group m a) t list who body, Y.O.verify 65 (pub f.1) f.2.1 f.2.2 = true ∧ (f.1, f.2.1) ∉ t.signed := by
  intro f hf
  obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 hf
  have hj := List.find?_some (Option.mem_def.1 hj)
  rw [decide_eq_true_eq] at hj
  exact ⟨h.1 m hm j hj.1 ▸ hj.2.2.1.2.2, hj.2.2.2⟩
theorem Fine.forgedJoin (h : Fine i pub t l) {m : Members} (hm : t.members = some m) (x req) :
    ∀ f ∈ forgedJoin (Y.group m a) t x req, Y.O.verify 65 (pub f.1) f.2.1 f.2.2 = true ∧ (f.1, f.2.1) ∉ t.signed := by
  intro f hf
  obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 hf
  have hj := List.find?_some (Option.mem_def.1 hj)
  rw [decide_eq_true_eq] at hj
  cases e : x.admit Y.O (Y.group m a) req <;> simp only [e, Except.toOption, Option.getD_some, Option.getD_none] at hj ⊢
  · cases hj.2.1
  · exact ⟨h.1 m hm j hj.1 ▸ (Joins.admitted e hj.2.1).2.2.2.2, hj.2.2⟩
theorem running (h : ¬ t.Stopped) : t.forged = none := by
  simpa using fun e => h (.inl e)
theorem Ends.relay (y : Move Y) (h : Fine i pub t l) : Ends i sk a k (relay a pub y t) l fun r => Fine i pub r.2 := by
  cases y with
  | point z =>
    rw [Whole.relay]; split
    · exact .after (Prog.Calls.call_zero rfl 0) fun _ => .pure h
    · exact .pure h
  | parcel κ j j' pc =>
    rw [Whole.relay]; split
    · split
      · exact .after (Count.signs.one _) fun _ => .after (Count.signs.one _) fun _ => .pure h
      · exact .pure h
    · exact .pure h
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
        exact this ▸ c.2
      · exact h
    · exact h
  | sign j b =>
    rw [Whole.relay]; split
    · rename_i c
      refine .map fun m => leaves_mono (Ends.askSign j b m) fun r hr => ⟨h.1, fun x hx => ?_, fun f e => ?_⟩
      · exact (hr x hx).elim (fun e => List.mem_cons_of_mem _ (h.2.1 x e)) fun e => e ▸ List.mem_cons_self
      · simp [running c.1] at e
    · exact .pure h
  | guess x => exact .pure h
  | ask κ j c =>
    rw [Whole.relay]; split
    · rename_i m hm
      split
      · exact .pure h
      · rename_i run
        have none := running fun e => run (.inl e)
        refine .after (.sample _ _) fun R => (Ends.quiet (Count.quiet ..) (serves_keeps _ _)).bind fun ⟨x', r, more, got, t'⟩ l' ⟨e, k1, k2⟩ => ?_
        subst e
        dsimp only at k1 k2 ⊢
        split
        · exact .pure h
        · refine .map ?_
          unfold signed
          split
          · refine .map fun m => leaves_mono (Ends.askSign j _ m) fun r hr => ⟨k1 ▸ h.1, fun x hx => ?_, fun f e => ?_⟩
            · exact (hr x hx).elim (fun e => List.mem_append_right _ (h.2.1 x e)) fun e => e ▸ List.mem_append_left _ List.mem_cons_self
            · rcases k2 with k2 | ⟨k2, -⟩
              · simp [k2, none] at e
              · cases k2
          · refine .pure ⟨k1 ▸ h.1, fun x hx => List.mem_append_right _ (h.2.1 x hx), fun f e => ?_⟩
            rcases k2 with k2 | ⟨rfl, ⟨list, who, body, k2⟩ | ⟨x, req, k2⟩⟩
            · simp [k2, none] at e
            · exact h.forgedIn hm list who body f (k2 ▸ e)
            · exact h.forgedJoin hm x req f (k2 ▸ e)
    · exact .pure h
theorem Ends.finish (E) (A : Adversary Y) : Ends i sk a k (finish a pub E A) [] fun r => Fine i pub r.2 := by
  obtain ⟨tail, e, ht⟩ := Last.finish_eq a pub E A
  rw [e]
  refine (Ends.serve (I := Fine i pub) (fun y _ _ h => .relay y h) _
    ⟨fun _ h => by simp [Kept.start] at h, fun _ h => by simp at h, fun _ h => by simp [Kept.start] at h⟩).bind fun r l h => ?_
  have last {t'} (ht : Last.Tested a r.2 t') : Fine i pub t' l := by
    rcases ht with rfl | ⟨-, m, list, who, body, hm, rfl⟩
    · exact h
    · exact ⟨h.1, h.2.1, h.forgedIn hm list who body⟩
  rcases ht r with ⟨F, t', e, -, c⟩ | ⟨j, pk, τ, who, M, s, σ, t', -, c, e⟩ <;> rw [e]
  · exact .pure (last c)
  · exact .after (Prog.Calls.call_zero rfl 0) fun _ => .pure (last c)

omit [Lock] in
theorem fixed_leaves {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ x ∈ (Common.fixed g p).support, P x := by
  intro x hx
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact lawWith_leaves h _ r hr
theorem forged_at (E) (A : Adversary Y) (i : Party Y) (T : Y.Table) :
    mean (Common.fixed T ((fun e => e.t.forged.map (·.1) = some i) <$> played E A)) ind ≤ mean (Common.fixed T (Euf.game E A i)) ind := by
  simp only [Euf.game, played, Fix.map, Fix.bind, Fix.sample, Fix.each, Fix.pure, mean_map, mean_bind, mean_pure]
  rw [mean_comm Y.keygen]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ i]
  refine mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_
  have pub : (fun j => (update k i k₀ j).1) = update (fun j => (k j).1) i k₀.1 := funext fun j => by
    by_cases e : j = i
    · subst e; simp
    · simp [e]
  rw [← logged_fst i a k k₀ _ (.empty, []), Fix.map, mean_map, pub]
  refine mean_mono _ fun r hr => ind_mono fun u => ?_
  have fine := fixed_leaves T (Ends.finish E A _) r hr
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 u
  have := fine.2.2 f hf
  rw [hf]
  exact ⟨by simpa using this.1, fun c => this.2 (fine.2.1 _ c)⟩
theorem whole_map (p : Dealing.O Y.G α) (E : α → Prop) :
    whole (E <$> p) = mean ((Env.random Point.law).law p) fun e => ind (E e) := by
  rw [whole_eq_lazy, ← Env.law_random, Env.law_map, ← mean_ind_true, mean_map]
theorem whole_mono {p q : Dealing.O Y.G Prop} (h : ∀ T, mean (Common.fixed T p) ind ≤ mean (Common.fixed T q) ind) :
    whole p ≤ whole q := lintegral_mono fun T => by simpa only [mean_ind_true] using h T
end Keyed

theorem forged_le (E) (A : Adversary Y) :
    whole ((fun e => e.t.forged.isSome) <$> played E A) ≤ .ofReal (∑ i, Y.scheme.euf World.rom.env (toForger E A i)) := by
  refine le_trans ?_ (ENNReal.ofReal_sum_of_nonneg fun i _ => Env.pr_nonneg _ _).ge
  rw [Keyed.whole_map]
  refine (mean_ind_mono _ (E' := fun e => ∃ i ∈ Finset.univ, e.t.forged.map (·.1) = some i) fun e _ h => ?_).trans
    ((mean_ind_exists_le ..).trans ?_)
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
    exact ⟨f.1, Finset.mem_univ _, by rw [hf]; rfl⟩
  · refine Finset.sum_le_sum fun i _ => le_trans ?_ (congrArg ENNReal.ofReal (Euf.euf_eq E A i)).ge
    rw [← Keyed.whole_map, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← whole_eq_lazy]
    exact Keyed.whole_mono (Keyed.forged_at E A i)

end Refine.Freshet.Whole
