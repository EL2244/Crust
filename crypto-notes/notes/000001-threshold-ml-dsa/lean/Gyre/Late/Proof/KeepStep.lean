import Gyre.Late.Proof.KeepInv
import Gyre.Engine.Proof.Safe
/-! # Each move keeps the invariant while the log is bound -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {ν : Fin p.procs → κ.Digest}

/-- What a move keeps: with a log that fits the table and is bound, the invariant and the keys of first data. -/
def KP (ν : Fin p.procs → κ.Digest) (T : (x : In κ) → x.Out) (s' : State κ) : Prop :=
  (∀ e ∈ s'.log, Entry.Fits F T e) → Bound s'.log → Inv ν s' ∧ AuxOK F s'

theorem Honest.keep {s s' : State κ} {n : ℕ} {x x' : Proc κ} (h : Honest ν s n x) (h1 : x'.party = x.party) (h2 : x'.hello = x.hello)
    (h3 : x'.job = x.job) (h4 : x'.batch = x.batch) (hb : x.batch.isSome) (hd : ∀ i a k, s.stored i a = some k → s'.stored i a = some k) :
    Honest ν s' n x' := by
  obtain ⟨a, b, c, -⟩ := h
  refine ⟨h1 ▸ a, by rw [h2]; exact b, fun c' a' w B hj => ?_, fun e => ?_⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (c c' a' w B (h3 ▸ hj)); rw [h1, hd _ _ _ hk]; rfl
  · rw [h4] at e; rw [e] at hb; cases hb

/-- When one process changes without moving party, job, hello, batch or own, the first member of each batch stays. -/
theorem stable_of_set (hν : Function.Injective ν) {s s' : State κ} (hI : Inv ν s) (hB : Bound s'.log) (hl : s.log <:+ s'.log)
    {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) (hp : s'.procs = s.procs.set n x')
    (h1 : x'.party = x.party) (h2 : x'.job = x.job) (h3 : x'.hello = x.hello) (h4 : x'.batch = x.batch) (h5 : x'.own = x.own) :
    MemberStable s s' := by
  have gets' (m : ℕ) : s'.procs[m]? = if m = n then some x' else s.procs[m]? := by rw [hp]; exact get_set hx m
  have mems (y : Proc κ) (hy : y ∈ s'.procs) : y = x' ∨ ∃ m, m ≠ n ∧ s.procs[m]? = some y := mem_set hx (hp ▸ hy)
  have uniq : ∀ (m m' : ℕ) y y', s'.procs[m]? = some y → s'.procs[m']? = some y' → y.party = y'.party →
      ∀ sid, y.batch.map (·.1) = some sid → y'.batch.map (·.1) = some sid → m = m' := by
    intro m m' y y' hy hy' hpy sid b b'
    refine unique_of hν hB (fun m y hy => ?_) (fun y hy sid M hb => ?_) (fun y hy => ?_) hy hy' hpy b b'
    · rw [gets' m] at hy; split at hy
      · rename_i hmn; cases hy; obtain ⟨-, q, -⟩ := hI.honest n x hx; rw [hmn, h3]; exact q
      · exact (hI.honest m y hy).2.1
    · rcases mems y hy with rfl | ⟨m, -, hm⟩
      · obtain ⟨obj, l, -⟩ := hI.joined x (List.mem_of_getElem? hx) sid M (h4 ▸ hb); exact ⟨obj, _, h2 ▸ hl.subset l⟩
      · obtain ⟨obj, l, -⟩ := hI.joined y (List.mem_of_getElem? hm) sid M hb; exact ⟨obj, _, hl.subset l⟩
    · rcases mems y hy with rfl | ⟨m, -, hm⟩
      · intro b hb; rw [h1, h3]; exact hI.listed x (List.mem_of_getElem? hx) b (h4 ▸ hb)
      · exact hI.listed y (List.mem_of_getElem? hm)
  intro sid i z hz
  obtain ⟨z1, z2, z3⟩ := member_spec hz
  by_cases hzn : z.2 = n
  · rw [hzn, hx] at z1; cases z1
    refine ⟨(x', n), ?_, h5⟩
    rw [← z2, ← h1]
    exact member_of_unique uniq (by rw [gets' n, if_pos rfl]) (by rw [h4]; exact z3)
  · refine ⟨z, ?_, rfl⟩
    rw [← z2]; exact member_of_unique uniq (by rw [gets' _, if_neg hzn]; exact z1) z3

theorem hook_log {β : Type} (c : Prog Q R β) (l : List (Entry κ)) :
    Leaves (fun r => r.2 = l) ((c.via fun a => call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inl a)).serve (resolve (κ := κ) F) l) := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact fun b => ih b
  | ask a k ih =>
    show Leaves _ ((call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inl a) >>= fun r => (k r).via _).serve (resolve F) l)
    rw [Common.serve_seq, Common.serve_call]
    refine lv_bind' (P' := fun r => r.2 = l) (show Leaves _ ((fun y => (y, l)) <$> call (R := Two R In.Out) (Sum.inl a)) from
      lv_map fun _ => rfl) fun r hr => ?_
    rw [hr]; exact ih r.1
/-- Only key generation stores. -/
theorem store_keygen {s : State κ} {x : Proc κ} {v note k o rho t s1} (h : (place Γ H E s x).1 = .show v note k)
    (hs : k o = .store rho t s1) : ∃ c, x.job = .keygen c := by
  unfold place at h
  cases hV : x.seen with
  | none => rw [hV] at h; cases h
  | some V =>
    rw [hV] at h
    change (node Γ H E s x V.D V.rest).1 = _ at h
    unfold node at h
    cases hj : x.job with
    | keygen c => exact ⟨c, rfl⟩
    | sign c a w B =>
      rw [hj] at h
      have : (program Γ H E (x.batch.elim 0 (rows (Job.sign c a w B) ·.2) * (#V.D - p.f)) (s.key x).2.2 (tape V.D x.points)
          ((Job.sign c a w B).task (s.key x).1 (s.key x).2.1 : Task p)).Safe (fun _ => False) false := by
        unfold program Job.task; dsimp only; split
        · exact safe_sign (S := Fq) _ _ _ _ _ _ _ _
        · trivial
      have := this.run V.rest
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim

theorem set_self {l : List (Proc κ)} {n : ℕ} {x : Proc κ} (hx : l[n]? = some x) : l.set n x = l := by
  refine List.ext_getElem? fun m => ?_
  rw [get_set hx m]; split
  · subst_vars; exact hx.symm
  · rfl

/-- Hashing bodies adds no list, first transcript or name. -/
def BodyCall : Q ⊕ Datum κ ⊕ In κ → Prop
  | .inr (.inl a) => ∀ d, ¬ Universal (Entry.datum a d)
  | _ => True
theorem resolve_body (l₀ : List (Entry κ)) (x : Q ⊕ Datum κ ⊕ In κ) (l : List (Entry κ)) (hx : BodyCall x)
    (hl : l₀ <:+ l ∧ ∀ e ∈ l, e ∉ l₀ → ¬ Universal e) :
    Leaves (fun r => l₀ <:+ r.2 ∧ ∀ e ∈ r.2, e ∉ l₀ → ¬ Universal e) (resolve (R := R) F x l) := by
  rcases x with a | a | a
  · exact lv_map fun _ => hl
  · exact lv_map fun _ => ⟨hl.1.trans (List.suffix_cons _ _), fun e he hn => by
      rcases List.mem_cons.1 he with rfl | he
      · exact hx _
      · exact hl.2 e he hn⟩
  · refine lv_map fun _ => ?_
    dsimp only; split
    · exact hl
    · exact ⟨hl.1.trans (List.suffix_cons _ _), fun e he hn => by
        rcases List.mem_cons.1 he with rfl | he
        · exact fun h => h
        · exact hl.2 e he hn⟩
theorem bodies_log {m : ℕ} (f : Fin m → List Fq) (l : List (Entry κ)) :
    Leaves (fun r => l <:+ r.2 ∧ ∀ e ∈ r.2, e ∉ l → ¬ Universal e)
      ((each m fun i => (hash (Q := Q) (R := R) (.body (f i)) : Act κ Q R κ.Digest)).serve (resolve F) l) := by
  have hc : AllCalls BodyCall (each m fun i => (hash (Q := Q) (R := R) (.body (f i)) : Act κ Q R κ.Digest)) :=
    AllCalls.each fun i => AllCalls.call fun _ h => h
  exact AllCalls.serve_inv (resolve F) (fun x l₀ hx hl => resolve_body F l x l₀ hx hl) hc ⟨List.suffix_refl _, fun e h h' => absurd h h'⟩
theorem safe_log {α : Type} (c : Act κ Q R α) (hc : AllCalls BodyCall c) (l : List (Entry κ)) :
    Leaves (fun r => l <:+ r.2 ∧ ∀ e ∈ r.2, e ∉ l → ¬ Universal e) (c.serve (resolve F) l) :=
  AllCalls.serve_inv (resolve F) (fun x l₀ hx hl => resolve_body F l x l₀ hx hl) hc ⟨List.suffix_refl _, fun e h h' => absurd h h'⟩
theorem part_calls (x : Proc κ) (sid V : κ.Digest) (G : Finset (Party p)) (u : κ.Slot) (a : Fq) :
    AllCalls BodyCall (part (Q := Q) (R := R) x sid V G u a) := by
  unfold part
  refine AllCalls.bind (AllCalls.call fun _ h => h) fun d => AllCalls.foldlM (fun a i _ => AllCalls.map _ (AllCalls.call trivial)) _
theorem each_facts {β : Type} {n : ℕ} (f : Fin n → Act κ Q R β) (Qf : Fin n → β → List (Entry κ) → Prop)
    (mono : ∀ i b l l', Qf i b l → l <:+ l' → Qf i b l')
    (hf : ∀ i l, Leaves (fun r => l <:+ r.2 ∧ Qf i r.1 r.2) ((f i).serve (resolve F) l)) (l : List (Entry κ)) :
    Leaves (fun r => l <:+ r.2 ∧ ∀ i, Qf i (r.1 i) r.2) ((each n f).serve (resolve F) l) := by
  induction n generalizing l with
  | zero => exact ⟨List.suffix_refl _, fun i => i.elim0⟩
  | succ n ih =>
    rw [Common.each_succ, Common.serve_seq]
    refine lv_bind' (hf 0 l) fun r₀ h₀ => ?_
    rw [Common.serve_seq]
    refine lv_bind' (ih (fun i => f i.succ) (fun i => Qf i.succ) (fun i => mono i.succ) (fun i => hf i.succ) r₀.2) fun r₁ h₁ => ?_
    refine ⟨h₀.1.trans h₁.1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using mono 0 r₀.1 r₀.2 r₁.2 h₀.2 h₁.1
    · simpa using h₁.2 j
/-- What a member learns of dealer `i` at its test. -/
def PtsFacts (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ) (pts : Rows p Fq)
    (l : List (Entry κ)) : Prop :=
  if i ∈ p.C then ∃ w key a γ u, (∃ d ∈ κ.pick (Late.listed M) x.party k.digests, Entry.datum (.parcel w) d ∈ l) ∧
      Entry.read (.kappa key sid i x.party) (κ.kappa w) ∈ l ∧ Entry.read (.stream key sid i x.party) u ∈ l ∧
      Entry.datum (.dealt sid i k.digests) a ∈ l ∧ Entry.read (.challenge a) γ ∈ l ∧
      pts = κ.spread (rows x.job M) u + κ.item (rows x.job M) w ∧ ∑ e, point x.party ^ e.val • k.sigma M i e = total γ pts
  else ∃ y ∈ s.member sid i, y.1.own = some k ∧ pts = fun t => (trim (rows x.job M) (ω.of y.2) t).at x.party
theorem PtsFacts.mono {ω : Coins p} {s : State κ} {x sid M i k pts} {l l' : List (Entry κ)} (h : PtsFacts ω s x sid M i k pts l)
    (hl : l <:+ l') : PtsFacts ω s x sid M i k pts l' := by
  unfold PtsFacts at h ⊢
  split at h
  · obtain ⟨w, key, a, γ, u, ⟨d, hd, h0⟩, h1, h2, h3, h4, h5, h6⟩ := h
    rw [if_pos ‹_›]
    exact ⟨w, key, a, γ, u, ⟨d, hd, hl.subset h0⟩, hl.subset h1, hl.subset h2, hl.subset h3, hl.subset h4, h5, h6⟩
  · rw [if_neg ‹_›]; exact h
theorem points_facts (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) (l : List (Entry κ)) :
    Leaves (fun r => l <:+ r.2 ∧ (∀ e ∈ r.2, e ∉ l → ¬ Universal e) ∧ ∀ pts, r.1 = some pts → PtsFacts ω s x sid M i k pts r.2)
      ((points (Q := Q) (R := R) ω s x sid M i k w).serve (resolve F) l) := by
  unfold points
  split
  · rename_i hC
    cases w with
    | none => exact ⟨List.suffix_refl _, fun e h h' => absurd h h', fun _ h => by cases h⟩
    | some w =>
      obtain ⟨parcel, key⟩ := w
      simp only [Option.elim]
      repeat' (first | (simp only [Common.serve_seq, Common.serve_map, Common.serve_pure, Common.serve_call, hash, look, resolve, pure_bind, bind_pure_comp, Functor.map_map, map_pure, bind_map_left, Function.comp_def, Bool.false_eq_true, if_false, if_true]) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | dsimp only)
      refine ⟨?_, fun e he hn => ?_, fun pts hp => ?_⟩
      · exact ((((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
      · simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | he
        all_goals first | exact fun h => h | exact absurd he hn
      · split at hp
        · rename_i d0 c0 u0 a0 g0 hc
          cases hp
          unfold PtsFacts; rw [if_pos hC]
          obtain ⟨d₁, d₂, d₃⟩ := hc
          refine ⟨parcel, key, a0, g0, u0, ⟨_, d₁, by simp⟩, by rw [← d₂]; simp, by simp, ?_, ?_, rfl, d₃⟩
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self
        · cases hp
  · rename_i hC
    refine ⟨List.suffix_refl _, fun e h h' => absurd h h', fun pts hp => ?_⟩
    unfold PtsFacts; rw [if_neg hC]
    simp only [Option.map_eq_some_iff, Option.filter_eq_some_iff] at hp
    obtain ⟨y, ⟨hy, ho⟩, rfl⟩ := hp
    exact ⟨y, hy, by simpa using ho, rfl⟩
theorem points_calls (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) : AllCalls BodyCall (points (Q := Q) (R := R) ω s x sid M i k w) := by
  unfold points
  split
  · cases w with
    | none => trivial
    | some w =>
      simp only [Option.elim, hash, look]
      repeat (first | exact AllCalls.pure _ | refine AllCalls.bind (AllCalls.call (fun _ h => h)) fun _ => ?_ | refine AllCalls.bind (AllCalls.call trivial) fun _ => ?_ | refine AllCalls.bind (AllCalls.bind (AllCalls.call (fun _ h => h)) fun _ => AllCalls.call trivial) fun _ => ?_ | trivial)
  · trivial
variable (T : (x : In κ) → x.Out)
theorem bound_of_suffix {l l' : List (Entry κ)} (h : l <:+ l') (b : Bound l') : Bound l := fun a b' d x y => b a b' d (h.subset x) (h.subset y)

/-- A move that changes one process a little, and hashes no list, first transcript or name. -/
theorem kept_small (hν : Function.Injective ν) {s s' : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    (hl : s.log <:+ s'.log) (hnew : ∀ e ∈ s'.log, e ∉ s.log → ¬ Universal e) {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x)
    (hbs : x.batch.isSome) (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') (h4 : x'.batch = x.batch) (h5 : x'.own = x.own)
    (hd : s'.disk = s.disk) (hf : s'.first = s.first) (hdi : s'.disclosed = s.disclosed) (hpok : POK s' x → POK s' x') :
    KP F ν T s' := by
  intro hF hB
  have hB0 := bound_of_suffix hl hB
  have hI0 := hI hB0
  have st := stable_of_set hν hI0 hB hl hx hp hg.1 hg.2.1 hg.2.2.1 h4 h5
  have pok_x : POK s' x := (hI0.pok (List.mem_of_getElem? hx)).mono (fun _ h => hl.subset h) (named_disk hd x) st
  exact inv_simple F hν hI0 (hA hB0) hB hF hl hnew hx hp hg hd hf hdi
    (Honest.keep (hI0.honest n x hx) hg.1 hg.2.2.1 hg.2.1 h4 hbs fun i a k h => by simp only [State.stored, hd] at h ⊢; exact h)
    (hpok pok_x)
/-- As kept_small, with new first entries, new stored shares and their names. -/
theorem kept_gen (hν : Function.Injective ν) {s s' : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    (hl : s.log <:+ s'.log) (hnew : ∀ e ∈ s'.log, e ∉ s.log → Universal e → ∃ sid V rho t d, e = .datum (.name sid V rho t) d)
    {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x)
    (hbs : x.batch.isSome) (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') (h4 : x'.batch = x.batch) (h5 : x'.own = x.own)
    {e : List (Share κ)} (hd : s'.disk = s.disk ++ e) {f : List (Job κ × κ.Digest × κ.Digest × ℕ)} (hf : s'.first = f ++ s.first)
    (hdi : s'.disclosed = s.disclosed) (hpok : POK s' x → POK s' x')
    (o_names : Inv ν s → ∀ sid V rho t dd, Entry.datum (.name sid V rho t) dd ∈ s'.log → Entry.datum (.name sid V rho t) dd ∉ s.log →
      ∃ k ∈ s'.disk, k.name = dd ∧ k.sid = sid)
    (o_disk : Inv ν s → ∀ k ∈ e, ∃ y ∈ s'.procs, y.party = k.party ∧ (∃ c, y.job = .keygen c) ∧ y.batch.map (·.1) = some k.sid ∧
      ∃ W ∈ y.seen, ∃ rest V, rest <+: W.rest ∧ Chain s'.log W.head rest V ∧ Entry.datum (.name k.sid V k.rho k.t) k.name ∈ s'.log)
    (o_first : Inv ν s → ∀ job sid V k, (job, sid, V, k) ∈ f → ∃ y ∈ s'.procs, y.job = job ∧ y.batch.map (·.1) = some sid ∧
      ∃ W ∈ y.seen, ∃ rest, rest <+: W.rest ∧ Chain s'.log W.head rest V)
    : KP F ν T s' := by
  intro hF hB
  have hB0 := bound_of_suffix hl hB
  have hI0 := hI hB0
  have st := stable_of_set hν hI0 hB hl hx hp hg.1 hg.2.1 hg.2.2.1 h4 h5
  have named_old (y : Proc κ) (hy : y ∈ s.procs) : s'.named y = s.named y := by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    exact named_of_append hd (hI0.honest m y hm).2.2.1
  have pok_x : POK s' x := (hI0.pok (List.mem_of_getElem? hx)).mono (fun _ h => hl.subset h) (named_old x (List.mem_of_getElem? hx)) st
  have mem_new : x' ∈ s'.procs := List.mem_of_getElem? (by rw [hp, get_set hx n, if_pos rfl])
  have grow (y : Proc κ) (hy : y ∈ s.procs) : ∃ y' ∈ s'.procs, y.Grows y' ∧ y'.job = y.job ∧ y'.party = y.party := by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    by_cases e : m = n
    · subst e; rw [hx] at hm; cases hm; exact ⟨x', mem_new, hg, hg.2.1, hg.1⟩
    · exact ⟨y, List.mem_of_getElem? (by rw [hp, get_set hx m, if_neg e]; exact hm), .refl y, rfl, rfl⟩
  have aux' : AuxOK F s' := by
    intro sid D h u dd hm
    by_cases hold : Entry.datum (.first sid D h u) dd ∈ s.log
    · obtain ⟨y, hy, b, e'⟩ := hA hB0 sid D h u dd hold
      obtain ⟨y', hy', g, gj, gp⟩ := grow y hy
      obtain ⟨M, eb⟩ := batch_of b
      refine ⟨y', hy', by rw [(g.2.2.2.1 _ eb).1]; rfl, ?_⟩
      have := named_old y hy
      rw [e', ← this]; simp only [State.named, State.key, gj, gp]
    · obtain ⟨_, _, _, _, _, h'⟩ := hnew _ hm hold trivial; cases h'
  refine ⟨inv_set F hν hI0 hB hF hl hx hp hg hd hf (dl := []) (by simp [hdi])
    (Honest.keep (hI0.honest n x hx) hg.1 hg.2.2.1 hg.2.1 h4 hbs fun i a k h => stored_of_append hd h) (hpok pok_x)
    (fun _ _ _ _ _ hm hold => by obtain ⟨_, _, _, _, _, h'⟩ := hnew _ hm hold trivial; cases h')
    (fun _ _ _ _ _ hm hold => by obtain ⟨_, _, _, _, _, h'⟩ := hnew _ hm hold trivial; cases h') aux' (o_names hI0) (o_disk hI0) (o_first hI0)
    (by simp), aux'⟩
/-- A test that passes. -/
theorem kept_test (hν : Function.Injective ν) {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid : κ.Digest} {M : Hellos κ} (hb : x.batch = some (sid, M))
    (hseen : x.seen = none) (ω : Coins p) {D : Finset (Party p)} {h : Party p → Option (Head κ)}
    {v : Party p → Option (Rows p Fq)} {l : List (Entry κ)} (hl : s.log <:+ l) (hnu : ∀ e ∈ l, e ∉ s.log → ¬ Universal e)
    (hc : x.party ∈ D ∧ p.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ (v i).isSome else h i = none)
    (hv : ∀ i pts, v i = some pts → ∃ k ∈ h i, PtsFacts ω s x sid M i k pts l) (d : κ.Digest) {x' : Proc κ}
    (e1 : x'.party = x.party) (e2 : x'.job = x.job) (e3 : x'.hello = x.hello) (e4 : x'.batch = x.batch) (e5 : x'.own = x.own)
    (e6 : x'.said = x.said) (e7 : x'.seen = some ⟨D, d, [], d⟩) (e8 : x'.points = fun i => (v i).getD 0)
    {s' : State κ} (hp : s'.procs = s.procs.set n x') (hlog : s'.log = .datum (.first sid D h (F.aux (s.named x))) d :: l)
    (hd : s'.disk = s.disk) (hf : s'.first = s.first) (hdi : s'.disclosed = s.disclosed) : KP F ν T s' := by
  intro hF hB
  have hl' : s.log <:+ s'.log := by rw [hlog]; exact hl.trans (List.suffix_cons _ _)
  have hB0 := bound_of_suffix hl' hB
  have I0 := hI hB0
  have hg : x.Grows x' := Proc.Grows.fresh e1 e2 e3 e4 e5 hseen
  have st := stable_of_set hν I0 hB hl' hx hp e1 e2 e3 e4 e5
  have pok_x : POK s' x := (I0.pok (List.mem_of_getElem? hx)).mono (fun _ h => hl'.subset h) (named_disk hd x) st
  have mem_new : x' ∈ s'.procs := List.mem_of_getElem? (by rw [hp, get_set hx n, if_pos rfl])
  have nu (e) (he : e ∈ s'.log) (hn : e ∉ s.log) (hu : Universal e) : e = .datum (.first sid D h (F.aux (s.named x))) d := by
    rw [hlog] at he
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · exact absurd hu (hnu e he hn)
  have pok' : POK s' x' := by
    refine ⟨fun sid' M' hb' => ?_, fun b hb' => ?_, fun b hb' V hV => ?_, fun W hW rest r hr => ?_, fun y rest hy => ?_⟩
    · rw [e4] at hb'; obtain ⟨obj, l1, k, hk, a, γ, l2, l3⟩ := pok_x.joined sid' M' hb'
      have en : s'.named x' = s'.named x := by simp only [State.named, State.key, e1, e2]
      exact ⟨obj, by rw [en, e2]; exact l1, k, by rw [e5]; exact hk, a, γ, by rw [e1]; exact l2, l3⟩
    · rw [e4] at hb'; rw [e1, e3]; exact pok_x.listed b hb'
    · rw [e4, hb] at hb'; cases hb'
      rw [e7] at hV; cases hV
      refine ⟨.nil, by rw [e1]; exact hc.1, hc.2.1, h, _, by rw [hlog]; exact List.mem_cons_self, fun i => ?_⟩
      have ci := hc.2.2 i
      split at ci
      · rename_i hi
        rw [if_pos hi]
        obtain ⟨hM, hvi⟩ := ci
        obtain ⟨pts, hpts⟩ := Option.isSome_iff_exists.1 hvi
        obtain ⟨k, hk, hf⟩ := hv i pts hpts
        refine ⟨hM, k, hk, ?_⟩
        have e : x'.points i = pts := by simp [e8, hpts]
        unfold PtsFacts at hf
        split at hf
        · rename_i hC
          rw [if_pos hC]
          obtain ⟨w, key, a, γ, u, ⟨dd, hd1, hd2⟩, f1, f2, f3, f4, f5, f6⟩ := hf
          have sub : ∀ e ∈ l, e ∈ s'.log := fun e h => by rw [hlog]; exact List.mem_cons_of_mem _ h
          rw [e1]
          exact ⟨w, key, a, γ, u, ⟨dd, hd1, sub _ hd2⟩, sub _ f1, sub _ f2, sub _ f3, sub _ f4, by rw [e2]; exact e.trans f5, by rw [e]; exact f6⟩
        · rename_i hC
          rw [if_neg hC]
          obtain ⟨y, hy, ho, -⟩ := hf
          obtain ⟨y', hy', e'⟩ := st _ _ y hy
          exact ⟨y', hy', e'.trans ho⟩
      · rename_i hi; rw [if_neg hi]; exact ci
    · rw [e7] at hW; cases hW; simp at hr
    · rw [e6] at hy
      have := pok_x.said y rest hy
      cases y with
      | vouch V' => obtain ⟨W, hW, -⟩ := this; rw [hseen] at hW; cases hW
      | shares V' d' => obtain ⟨⟨W, hW, -⟩, -⟩ := this; rw [hseen] at hW; cases hW
      | vote => trivial
  have grow (y : Proc κ) (hy : y ∈ s.procs) : ∃ y' ∈ s'.procs, y.Grows y' ∧ y'.job = y.job ∧ y'.party = y.party := by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    by_cases e : m = n
    · subst e; rw [hx] at hm; cases hm; exact ⟨x', mem_new, hg, e2, e1⟩
    · exact ⟨y, List.mem_of_getElem? (by rw [hp, get_set hx m, if_neg e]; exact hm), .refl y, rfl, rfl⟩
  have aux' : AuxOK F s' := by
    intro sid' D' h' u' dd hm
    by_cases hold : Entry.datum (.first sid' D' h' u') dd ∈ s.log
    · obtain ⟨y, hy, b, e'⟩ := hA hB0 sid' D' h' u' dd hold
      obtain ⟨y', hy', g, gj, gp⟩ := grow y hy
      obtain ⟨M', eb⟩ := batch_of b
      refine ⟨y', hy', by rw [(g.2.2.2.1 _ eb).1]; rfl, ?_⟩
      rw [e', named_disk hd]; simp only [State.named, State.key, gj, gp]
    · have := nu _ hm hold trivial
      simp only [Entry.datum.injEq, Datum.first.injEq] at this
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := this
      exact ⟨x', mem_new, by simp [e4, hb], by rw [named_disk hd]; simp only [State.named, State.key, e1, e2]⟩
  refine ⟨inv_set F hν I0 hB hF hl' hx hp hg (e := []) (by simp [hd]) (f := []) (by simp [hf]) (dl := []) (by simp [hdi])
    (Honest.keep (I0.honest n x hx) e1 e3 e2 e4 (by simp [hb]) fun i a k h => by simp only [State.stored, hd] at h ⊢; exact h) pok'
    (fun _ _ _ _ _ hm hold => by have := nu _ hm hold trivial; cases this)
    (fun sid' D' h' u' dd hm hold => by
      have := nu _ hm hold trivial
      simp only [Entry.datum.injEq, Datum.first.injEq] at this
      obtain ⟨⟨rfl, rfl, rfl, -⟩, rfl⟩ := this
      exact ⟨x', mem_new, by simp [e4, hb], _, e7, rfl, rfl⟩)
    aux' (fun _ _ _ _ _ hm hold => by have := nu _ hm hold trivial; cases this) (by simp) (by simp) (by simp), aux'⟩
theorem kp_self {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) : KP F ν T s := fun _ hB => ⟨hI hB, hA hB⟩
theorem step_kept (hν : Function.Injective ν) (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ)
    (mv : Move κ) (s : State κ) (z : σ) (hx : s.procs[n]? = some x) (hb : x.batch = some (sid, M))
    (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) :
    Leaves (fun r => KP F ν T { r.1.2.1 with log := r.2 }) ((step F Γ H E hook ω n x sid M mv s z).serve (resolve F) s.log) := by
  unfold step
  generalize hpl : place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  have hbs : x.batch.isSome := by simp [hb]
  split
  · -- vote
    refine lv_pure ?_
    dsimp only
    split
    · exact kp_self F T hI hA
    · exact kept_small F T hν hI hA (List.suffix_refl _) (fun e h h' => absurd h h') hx hbs rfl
        (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl fun h => h.said_cons (.vote, _) trivial true
  · -- disclose
    refine lv_pure ?_
    dsimp only
    split
    · intro hF hB
      obtain ⟨I0, A0⟩ := kp_self F T hI hA hF hB
      have hm : (s.member sid x.party).isSome := by
        unfold State.member
        exact List.find?_isSome.2 ⟨(x, n), List.mem_zipIdx_iff_getElem?.2 (by simpa using hx), by simp [hb]⟩
      have hd' : ∀ j sid', (j, sid') ∈ (x.party, sid) :: s.disclosed → (s.member sid' j).isSome := by
        intro j sid' h
        rcases List.mem_cons.1 h with h | h
        · cases h; exact hm
        · exact I0.disclosed j sid' h
      exact ⟨{ I0 with disclosed := hd' }, A0⟩
    · exact kp_self F T hI hA
  · -- the move `test`
    split
    · exact lv_pure (kp_self F T hI hA)
    · rename_i D h w pads hns
      have hhalt : x.halted = false := by simpa using fun e => hns (Or.inl e)
      have hseen : x.seen = none := by simpa using fun e => hns (Or.inr e)
      rw [Common.serve_seq]
      refine lv_bind' (lv_and (each_facts F _ (fun i o l => ∀ pts, o = some pts → ∃ k ∈ h i, PtsFacts ω s x sid M i k pts l)
        (fun i b l l' hb' hl => fun pts hp => (hb' pts hp).imp fun k ⟨hk, hf⟩ => ⟨hk, hf.mono hl⟩) (fun i l => ?_) s.log)
        (safe_log F _ (AllCalls.each fun i => ?_) s.log)) fun r ⟨⟨hr1, hr2⟩, hr3⟩ => ?_
      · cases hi : h i with
        | none => exact ⟨List.suffix_refl _, fun pts hp => by cases hp⟩
        | some k =>
          exact lv_mono (points_facts F ω s x sid M i k (w i) l) fun r hr => ⟨hr.1, fun pts hp => ⟨k, rfl, hr.2.2 pts hp⟩⟩
      · cases h i with
        | none => trivial
        | some k => exact points_calls ..
      · split
        · rename_i hc
          simp only [Common.serve_map, hash, Common.serve_call, resolve, bind_map_left, Function.comp_def, Functor.map_map]
          refine lv_map fun d => ?_
          exact kept_test F T hν hI hA hx hb hseen ω hr3.1 hr3.2 hc (fun i pts hp => hr2 i pts hp) d
            (x' := { x with points := (fun i => (r.1 i).getD 0), pads := pads, seen := some ⟨D, d, [], d⟩ })
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · exact lv_pure (kept_small F T hν hI hA hr3.1 hr3.2 hx (by simp [hb]) rfl (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            fun hp => hp.halt)
  · split
    · rename_i hh hV
      split
      · -- parts
        split
        · refine lv_mono (lv_and (safe_log F _ (AllCalls.map _ (AllCalls.mapM fun i _ => ?_)) s.log)
            (lv_serve (lv_map (P := fun y : List Fq × State κ × σ => y.2.1 = s) fun _ => rfl) _ _)) fun r ⟨hr, e⟩ => ?_
          · split
            · split
              · exact part_calls ..
              · trivial
            · trivial
          · rw [e]
            exact kept_small F T hν hI hA hr.1 hr.2 hx hbs (set_self hx).symm (.refl x) rfl rfl rfl rfl rfl id
        · exact lv_pure (kp_self F T hI hA)
      all_goals
        repeat' (first | (simp only [Common.serve_seq, Common.serve_map, Common.serve_pure, Common.serve_call, hash, look, resolve, pure_bind, bind_pure_comp, Functor.map_map, map_pure, bind_map_left, Function.comp_def, Bool.false_eq_true, if_false, if_true]) | (refine lv_bind' (hook_log F _ _) fun r hr => ?_; obtain ⟨⟨v', z'⟩, l'⟩ := r; dsimp only at hr; subst hr) | (refine lv_bind' (bodies_log F _ _) fun r hbody => ?_) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | split | dsimp only)
      case h_7.isTrue =>
        exact kept_gen F T hν hI hA (List.suffix_cons _ _)
              (fun e he hn hu => by rcases List.mem_cons.1 he with rfl | he; exacts [hu.elim, absurd he hn]) hx hbs rfl
              (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl (e := []) (by simp) (f := [_]) rfl rfl
              (fun h => h.said_cons (.shares _ _, _) ⟨⟨_, hV, by simp [hV], by simpa [hV] using (h.tested _ hb _ hV).1⟩, _, List.mem_cons_self⟩ x.halted)
              (fun _ _ _ _ _ _ hm hn => by simp only [List.mem_cons] at hm; rcases hm with h | h <;> first | cases h | exact absurd h hn) (by simp)
              (fun I0 job sid' V' k' hk => by
                simp only [List.mem_singleton, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
                exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1), rfl, by simp [hb],
                  _, hV, _, List.prefix_refl _, ((I0.tested x (List.mem_of_getElem? hx) _ hb _ hV).1).mono fun _ h => by simp [h]⟩)
  
      all_goals
        first
        | exact kp_self F T hI hA
        | exact kept_small F T hν hI hA (List.suffix_cons _ _)
            (fun e he hn => by rcases List.mem_cons.1 he with rfl | he; exacts [fun h => h, absurd he hn]) hx hbs rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            (fun h => h.next hV _ _ List.mem_cons_self (fun r e => by cases e) (h.tested _ hb _ hV).1)
        | exact kept_small F T hν hI hA ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
            (fun e he hn => by
              rcases List.mem_cons.1 he with rfl | he
              · exact fun h => h
              rcases List.mem_cons.1 he with rfl | he
              · exact fun h => h
              exact absurd he hn) hx hbs rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            (fun h => h.next hV _ _ List.mem_cons_self (fun r e => by cases e; exact List.mem_cons_of_mem _ List.mem_cons_self)
              (h.tested _ hb _ hV).1)
        | exact kept_small F T hν hI hA (List.suffix_refl _) (fun e h h' => absurd h h') hx hbs rfl
            (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            (fun h => h.said_cons (.vouch _, _) ⟨_, hV, by simp [hV], by simpa [hV] using (h.tested _ hb _ hV).1⟩ x.halted)
        | exact kept_small F T hν hI hA (List.suffix_cons _ _)
            (fun e he hn => by rcases List.mem_cons.1 he with rfl | he; exacts [fun h => h, absurd he hn]) hx hbs rfl
            (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            (fun h => h.said_cons (.shares _ _, _) ⟨⟨_, hV, by simp [hV], by simpa [hV] using (h.tested _ hb _ hV).1⟩, _, List.mem_cons_self⟩ x.halted)
        | exact kept_gen F T hν hI hA ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
            (fun e he hn hu => by
              simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
              · exact hu.elim
              · exact hu.elim
              · exact absurd he hn) hx hbs rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl (e := []) (by simp) (f := [_]) rfl rfl
            (fun h => (h.said_cons (.shares _ _, _) ⟨⟨_, hV, by simp [hV], by simpa [hV] using (h.tested _ hb _ hV).1⟩, _, List.mem_cons_of_mem _ List.mem_cons_self⟩ x.halted).next hV _ _
              List.mem_cons_self (fun r e => by cases e) ((h.tested _ hb _ hV).1))
            (fun _ _ _ _ _ _ hm hn => by simp only [List.mem_cons] at hm; rcases hm with h | h | h <;> first | cases h | exact absurd h hn) (by simp)
            (fun I0 job sid' V' k' hk => by
              simp only [List.mem_singleton, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
              exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1), rfl, by simp [hb],
                _, rfl, _, List.prefix_append _ _, ((I0.tested x (List.mem_of_getElem? hx) _ hb _ hV).1).mono fun _ h => by simp [h]⟩)
        | exact kept_small F T hν hI hA ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
            (fun e he hn => by
              simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
              · exact fun h => h
              · exact fun h => h
              · exact absurd he hn) hx hbs rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            (fun h => (h.said_cons (.shares _ _, _) ⟨⟨_, hV, by simp [hV], by simpa [hV] using (h.tested _ hb _ hV).1⟩, _, List.mem_cons_of_mem _ List.mem_cons_self⟩ x.halted).next hV _ _
              List.mem_cons_self (fun r e => by cases e) ((h.tested _ hb _ hV).1))
        | exact kept_small F T hν hI hA hbody.1 hbody.2 hx hbs (set_self hx).symm (.refl x) rfl rfl rfl rfl rfl id
        | exact kept_small F T hν hI hA (hbody.1.trans (List.suffix_cons _ _))
            (fun e he hn => by rcases List.mem_cons.1 he with rfl | he; exacts [fun h => h, hbody.2 e he hn]) hx hbs rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
            (fun h => h.next hV _ _ List.mem_cons_self (fun r e => by cases e) (h.tested _ hb _ hV).1)
        | exact kept_gen F T hν hI hA ((hbody.1.trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _))
            (fun e he hn hu => by
              simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
              · exact ⟨_, _, _, _, _, rfl⟩
              · exact hu.elim
              · exact (hbody.2 e he hn hu).elim) hx hbs rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl (e := [_]) rfl (f := []) rfl rfl
            (fun h => h.next hV _ _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun r e => by cases e) (h.tested _ hb _ hV).1)
            (fun _ sid' V' rho' t' dd hm hn => by
              simp only [List.mem_cons] at hm; rcases hm with h | h | h
              · simp only [Entry.datum.injEq, Datum.name.injEq] at h; obtain ⟨⟨rfl, -, rfl, rfl⟩, rfl⟩ := h
                exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
              · cases h
              · exact absurd trivial (hbody.2 _ h hn))
            (fun I0 k' hk => by
              simp only [List.mem_singleton] at hk; subst hk
              obtain ⟨c', hc'⟩ := store_keygen Γ H E (by rw [hpl]) ‹_›
              exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1), rfl, ⟨c', hc'⟩, by simp [hb],
                _, rfl, _, _, List.prefix_refl _,
                Chain.snoc (((I0.tested x (List.mem_of_getElem? hx) _ hb _ hV).1).mono fun _ h => by simp [hbody.1.subset h])
                  (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩)
            (fun _ _ _ _ _ h => by cases h)
    · exact lv_pure (kp_self F T hI hA)
end Gyre.Late
