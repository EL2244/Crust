import Refine.Gyre.Proof.Shadow
import Refine.Gyre.Proof.Chosen
import Gyre.Party.Statement.Coordinator
/-! # The public side of a set of attempts

The coordinator holds no share. It follows each attempt by its opened values: the challenge, the test, the band and the
signature read these alone. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
open _root_.Gyre.Band.Engine (atLeast)

/-- The circuit opens n plain values, and on any answer P holds of the answer and the rest. -/
def Asked {α : Type} (c : Circ Fq α) (n : ℕ) (P : Slice U32 → Circ Fq α → Prop) : Prop :=
  ∃ v k, c = .ask ⟨[], v⟩ k ∧ v.length = n ∧ ∀ (o : Slice U32) w, Holds o.val w → w.length = n → P o (k w)
abbrev Attempt := Circ Fq (Option Sig)
/-- After the public test: the mask opens and gives the signature, or the attempt has ended. -/
def Passed (key : finish.Key) (ch : finish.Challenge) (sig : Slice U32 → Result (Option (alloc.vec.Vec U8))) (n : ℕ) (c : Attempt)
    (pass : Bool) : Prop :=
  if pass then Asked c n fun o c => ∃ σ, c = .ret (some σ) ∧ sig o ⦃ Signed key ch σ ⦄ else c = .ret none
def Banded (key : finish.Key) (ch : finish.Challenge) (d : finish.Doubt) (c : Attempt) : Prop :=
  finish.Doubt.opens d ⦃ n => n.val = opensOf d ⦄ ∧ opensOf d ≤ 120 ∧
  Asked c (opensOf d) fun o c => finish.Doubt.accepts d o ⦃ Passed key ch (finish.Doubt.signature d key ch) 1280 c ⦄
def Judged (key : finish.Key) (dv : alloc.vec.Vec U32) (ch : finish.Challenge) (o : Slice U32) (c : Attempt) : circuit.Form → Prop
  | .Short => finish.accepts key ch o ⦃ Passed key ch (finish.signature key ch o) 640 c ⦄
  | .Wide => finish.Doubt.new key ch dv.deref o ⦃ d => Banded key ch d c ⦄
def Challenged (form : circuit.Form) (key : finish.Key) (dv : alloc.vec.Vec U32) (ch : finish.Challenge) (c : Attempt) : Prop :=
  Asked c 2816 fun o c => Judged key dv ch o c form
def Begun (form : circuit.Form) (key : finish.Key) (mu : Array U8 64#usize) (dv : alloc.vec.Vec U32) (c : Attempt) : Prop :=
  Asked c 308 fun o c => finish.challenge mu dv.deref o ⦃ ch => Challenged form key dv ch c ⦄
/-- The challenge was made from these high bits. -/
def High (ch : finish.Challenge) (w : Vec 6 (ZMod 16)) : Prop :=
  Mldsa.vi ch.w1.val 6 = .ofFn fun i => .ofFn fun j => ((w (finProdFinEquiv (i, j))).val : ℤ)

theorem Opens.asked {α : Type} {c : Circ Fq α} {n call} {P : Slice U32 → List Fq → Circ Fq α → Prop} {Q : Slice U32 → Circ Fq α → Prop}
    (h : Opens c n call P) (e : ∀ o w c, P o w c → Q o c) : Asked c n Q :=
  let ⟨v, k, h1, h2, _, h4⟩ := h; ⟨v, k, h1, h2, fun o w a b => e _ _ _ (h4 o w a b)⟩
theorem Opens.askedLeast {α : Type} {c : Circ Fq α} {n call} {P : Slice U32 → List Fq → Circ Fq α → Prop} {Q : Slice U32 → Circ Fq α → Prop}
    (h : Opens c n call P) (j : ℕ) (e : ∀ o w c, P o w c → Q o (atLeast j c)) : Asked (atLeast (j + 1) c) n Q := by
  obtain ⟨v, k, rfl, h2, -, h4⟩ := h
  exact ⟨v, _, rfl, h2, fun o w a b => e _ _ _ (h4 o w a b)⟩
/-- Some words hold any short list of values. -/
theorem exists_holds (l : List Fq) (h : l.length ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec U32, Holds v.val l := by
  have big : 2 ^ 31 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac
  refine ⟨.from (l.map fun x => UScalar.ofNatCore x.val ((ZMod.val_lt x).trans (by decide))) (by simp; omega), ?_⟩
  unfold Holds nats
  rw [alloc.vec.Vec.from_val, List.map_map]
  exact List.map_congr_left fun x _ => by simp
theorem holds_words {l l' : List U32} {w : List Fq} (h : Holds l w) (h' : Holds l' w) : l = l' :=
  List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h.trans h'.symm)
theorem pub_short (m : Ready Fq) : (suite .Short).pub m = List.ofFn m.d := by unfold suite Engine.gyre; dsimp only
theorem pub_wide (m : Band.Circuit.Ready Fq) : (suite .Wide).pub m = List.ofFn m.d := by unfold suite Band.Engine.band; dsimp only
theorem exists_ready (form : circuit.Form) (m : (suite form).Ready Fq) {dv : alloc.vec.Vec U32} (h : Holds dv.val ((suite form).pub m)) :
    ∃ r, Prepared form r m ∧ r.d = dv := by
  have one {n : ℕ} (f : Fin n → Fq) (hn : n ≤ 2 ^ 31) := exists_holds (List.ofFn f) (by rwa [List.length_ofFn])
  cases form
  · obtain ⟨a, ha⟩ := one m.xi (by decide); obtain ⟨b, hb⟩ := one m.m (by decide)
    obtain ⟨c, hc⟩ := one m.x (by decide); obtain ⟨e, he⟩ := one m.e (by decide)
    exact ⟨⟨a, b, alloc.vec.Vec.new _, c, e, dv⟩, show ReadyIs _ _ from ⟨ha, hb, rfl, hc, he, pub_short m ▸ h⟩, rfl⟩
  · obtain ⟨a, ha⟩ := one m.xi (by decide); obtain ⟨b, hb⟩ := one m.m (by decide); obtain ⟨b', hb'⟩ := one m.m' (by decide)
    obtain ⟨c, hc⟩ := one m.x (by decide); obtain ⟨e, he⟩ := one m.e (by decide)
    exact ⟨⟨a, b, b', c, e, dv⟩, show WideIs _ _ from ⟨ha, hb, hb', hc, he, pub_wide m ▸ h⟩, rfl⟩
theorem Prepared.pub {form r m} (h : Prepared form r m) : Holds r.d.val ((suite form).pub m) := by
  cases form
  exacts [pub_short m ▸ (show ReadyIs _ _ from h).2.2.2.2.2, pub_wide m ▸ (show WideIs _ _ from h).2.2.2.2.2]
/-- Each attempt with the opened value in dv runs as its public calls say, on any shares. -/
theorem begun {key rho t} (hk : KeyIs key rho t) (form : circuit.Form) (s1 : Vec 5 Fq) (m : (suite form).Ready Fq) {dv : alloc.vec.Vec U32}
    (h : Holds dv.val ((suite form).pub m)) (mu : Array U8 64#usize) :
    Begun form key mu dv ((suite form).finish H (E rho) t s1 m (bytes mu.val)) := by
  obtain ⟨r, hm, rfl⟩ := exists_ready form m h
  obtain ⟨share, hs⟩ := exists_holds (List.ofFn s1) (by rw [List.length_ofFn]; decide)
  rw [← deref_val] at hs
  obtain ⟨hat, e, h1⟩ := spec_imp_exists (finishes key rho t _ s1 hk hs)
  have h2 := finishesWide key rho t _ s1 hk hs
  rw [e, spec_ok] at h2
  cases form
  · refine (h1 r m mu hm).asked fun o _ c h => spec_mono h fun ch h => h.asked fun o _ c h => spec_mono h ?_
    rintro (_ | _) h
    exacts [h, (if_pos rfl).mpr (((if_pos rfl).mp h).asked fun _ _ _ h => h)]
  · refine (h2 r m mu hm).askedLeast 2 fun o _ c h => spec_mono h fun ch h => h.askedLeast 1 fun o _ c h => spec_mono h fun d h => ?_
    obtain ⟨small, -, h⟩ := spec_imp_exists h
    obtain ⟨n, en, h⟩ := spec_imp_exists h
    rw [Banded, opensOf_eq en, en, spec_ok]
    cases small
    · obtain ⟨h0, rfl, -, ha⟩ := h
      refine ⟨rfl, by omega, [], _, rfl, h0.symm, fun o _ _ _ => spec_mono (ha o) ?_⟩
      rintro _ rfl; rfl
    · refine ⟨rfl, h.1, h.2.askedLeast 0 fun o _ c h => spec_mono h ?_⟩
      rintro (_ | _) h
      exacts [h, (if_pos rfl).mpr (((if_pos rfl).mp h).asked fun _ _ _ h => h)]
theorem ChallengeIs.high' {ch mu w} (h : ChallengeIs ch mu w) : High ch w := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [Mldsa.vi, Vector.getElem_ofFn, Mldsa.ri_getElem _ _ hj]
  rw [h.high i hi j hj, nth_lt _ (by omega)]
  exact congrArg (fun k => ((w k).val : ℤ)) (Fin.ext (by simp [finProdFinEquiv]; omega))
/-- The high bits of the challenge, from the opened value D and the digits. -/
theorem challenge_high (mu : Array U8 64#usize) {dv : alloc.vec.Vec U32} {D : List Fq} (hd : Holds dv.val D) (hD : D.length = 1536)
    {o : Slice U32} {u : List Fq} (ho : Holds o.val (u.take 308)) (hu : 308 ≤ u.length) : finish.challenge mu dv.deref o ⦃ ch =>
      High ch fun j => -((D.getD j 0).val : ZMod 16) + (unpack 5 16 (u.getD · 0) j : ℕ) + 1 ⦄ := by
  have r : Reads o.val 308 (u.getD · 0) := by
    have := ho.reads
    rw [List.length_take, min_eq_left hu] at this
    exact this.congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  refine spec_mono (challenge_spec mu (reads_deref (hD ▸ hd.reads)) r) fun ch h => ?_
  have := h.high'
  convert this using 2
  ring

/-- Attempts that each open plain values show them in a row, and each reads its stretch of the answer. -/
theorem asked_round {γ α : Type} {n : γ → ℕ} {P : γ → Slice U32 → Circ Fq α → Prop}
    {xs : List γ} {cs : List (Circ Fq α)} (h : List.Forall₂ (fun a c => Asked c (n a) (P a)) xs cs) :
    (xs ≠ [] → ∃ v : List Fq, v.length = (xs.map n).sum ∧ ∀ K j note, byShows K (together false (j + 1) cs) note =
        .show v note fun u => byShows K (together false j (fed cs u))) ∧
      ∀ u : List Fq, u.length = (xs.map n).sum → (fed cs u).length = xs.length ∧ ∀ i a, xs[i]? = some a →
        ((xs.take i).map n).sum + n a ≤ u.length ∧ ((cs.take i).flatMap partOf).length = ((xs.take i).map n).sum ∧
        ∃ c, (fed cs u)[i]? = some c ∧ ∀ o : Slice U32, Holds o.val ((u.drop ((xs.take i).map n).sum).take (n a)) → P a o c := by
  have parts : ∀ {xs cs}, List.Forall₂ (fun a (c : Circ Fq α) => Asked c (n a) (P a)) xs cs →
      (cs.flatMap partOf).length = (xs.map n).sum := by
    intro xs cs h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨v, k, rfl, h2, -⟩ := h
      simp only [List.flatMap_cons, List.length_append, ih]; simp [partOf, gatesOf, h2]
  refine ⟨fun hne => ⟨(cs.flatMap partOf).map fun g => -g.2.2, by rw [List.length_map, parts h], fun K j note => ?_⟩,
    fun u hu => ⟨by rw [fed, List.length_mapIdx, h.length_eq], ?_⟩⟩
  · simp only [together]
    split
    · rename_i hr
      obtain _ | ⟨⟨v, k, rfl, -⟩, -⟩ := h
      · exact absurd rfl hne
      · simpa using hr _ (List.mem_cons_self ..)
    · rfl
  intro i a ha
  obtain ⟨c, hc, v, k, rfl, hv, hP⟩ := forall₂_at h.flip ha
  have pre := parts (List.forall₂_take i h)
  have hle : ((xs.take i).map n).sum + n a ≤ (xs.map n).sum := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    have := sum_take_succ n xs hi
    omega
  refine ⟨by omega, pre, _, by unfold fed; rw [List.getElem?_mapIdx, hc]; rfl, fun o ho => ?_⟩
  dsimp only
  rw [pre, show (gatesOf (⟨[], v⟩ : Round Fq)).length = n a by simp [gatesOf, hv]]
  exact hP o _ ho (by rw [List.length_take, List.length_drop]; omega)

/-! ## The set that the coordinator of the specification keeps -/
abbrev Followed := List (Attempt × Vec 6 (ZMod 16))
theorem fed_cons {α : Type} (c : Circ Fq α) (cs : List (Circ Fq α)) (u : List Fq) : fed (c :: cs) u =
    (match c with | .ret a => .ret a | .ask r k => k (u.take (gatesOf r).length)) :: fed cs (u.drop (partOf c).length) := by
  unfold fed
  rw [List.mapIdx_cons]
  congr 1
  · cases c <;> simp
  · congr 1; funext i x; cases x <;> simp [List.drop_drop]
theorem feed_fst (b : Bool) (l : Followed) (u : List Fq) : (Party.Lead.feed b l u).map (·.1) = fed (l.map (·.1)) u := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨_ | ⟨r, k⟩, w⟩ := x <;> simp only [Party.Lead.feed, List.map_cons, fed_cons, ih] <;> rfl
theorem feed_snd (l : Followed) (u : List Fq) : (Party.Lead.feed false l u).map (·.2) = l.map (·.2) := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => obtain ⟨_ | ⟨r, k⟩, w⟩ := x <;> simp [Party.Lead.feed, ih]
theorem feed_first (l : Followed) (u : List Fq) {i : ℕ} {r k w} (h : l[i]? = some (.ask r k, w)) :
    ((Party.Lead.feed true l u).map (·.2))[i]? = some fun j =>
      w j + (unpack 5 16 ((u.drop (((l.map (·.1)).take i).flatMap partOf).length).getD · 0) j : ℕ) + 1 := by
  induction l generalizing u i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => cases h; rfl
    | succ i =>
      obtain ⟨_ | ⟨r', k'⟩, w'⟩ := x
      · simpa [Party.Lead.feed, partOf] using ih u (by simpa using h)
      · simpa [Party.Lead.feed, partOf, List.drop_drop] using ih (u.drop (gatesOf r').length) (by simpa using h)
theorem find_running {l : Followed} {j : ℕ} {r k w} (h : ∀ i < j, (l.map (·.1))[i]? = some (.ret none)) (hj : l[j]? = some (.ask r k, w)) :
    l.find? Party.Lead.running = some (.ask r k, w) := by
  induction j generalizing l with
  | zero => obtain _ | ⟨c, l⟩ := l <;> cases hj; rfl
  | succ j ih =>
    obtain _ | ⟨⟨c, _⟩, l⟩ := l
    · cases hj
    · cases h 0 (Nat.succ_pos _)
      exact ih (l := l) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) hj
end Refine.Gyre
