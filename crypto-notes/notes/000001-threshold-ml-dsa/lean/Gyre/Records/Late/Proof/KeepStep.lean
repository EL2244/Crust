import Gyre.Records.Late.Proof.KeepInv
/-! # Each move keeps the invariant while the log is bound -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {ν : Fin p.procs → κ.Digest}

/-- What a move keeps: with a log that fits the table and is bound, the invariant and the keys of first data. -/
def KP (ν : Fin p.procs → κ.Digest) (T : (x : In κ) → x.Out) (s' : State κ) : Prop :=
  (∀ e ∈ s'.log, Entry.Fits F T e) → Bound s'.log → Inv ν s' ∧ AuxOK F s'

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
def PtsFacts (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ) (pts : Rows p Fq)
    (l : List (Entry κ)) : Prop :=
  if i ∈ p.C then ∃ w key a γ u, (∃ d ∈ κ.pick x.job.com (Late.listed M) x.party k.digests, Entry.datum (.parcel w) d ∈ l) ∧
      Entry.read (.kappa key sid (num x.job.com i) (num x.job.com x.party)) (κ.kappa w) ∈ l ∧
      Entry.read (.stream key sid (num x.job.com i) (num x.job.com x.party)) u ∈ l ∧
      Entry.datum (.dealt sid (num x.job.com i) k.digests) a ∈ l ∧ Entry.read (.challenge a) γ ∈ l ∧
      pts = κ.spread (rows x.job M) u + κ.item (rows x.job M) w ∧
      (∀ e, x.job.com.f < e.val → k.sums e = 0) ∧ ∑ e, x.job.com.point x.party ^ e.val • k.sigma x.job.com M i e = total γ pts
  else ∃ y ∈ s.member sid i, y.1.own = some k
theorem PtsFacts.mono {s : State κ} {x sid M i k pts} {l l' : List (Entry κ)} (h : PtsFacts s x sid M i k pts l)
    (hl : l <:+ l') : PtsFacts s x sid M i k pts l' := by
  unfold PtsFacts at h ⊢
  split at h
  · obtain ⟨w, key, a, γ, u, ⟨d, hd, h0⟩, h1, h2, h3, h4, h5, h6⟩ := h
    rw [if_pos ‹_›]
    exact ⟨w, key, a, γ, u, ⟨d, hd, hl.subset h0⟩, hl.subset h1, hl.subset h2, hl.subset h3, hl.subset h4, h5, h6⟩
  · rw [if_neg ‹_›]; exact h
theorem points_facts (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) (l : List (Entry κ)) :
    Leaves (fun r => l <:+ r.2 ∧ (∀ e ∈ r.2, e ∉ l → ¬ Universal e) ∧ ∀ pts, r.1 = some pts → PtsFacts s x sid M i k pts r.2)
      ((points (Q := Q) (R := R) ω s x sid M i k w).serve (resolve F) l) := by
  unfold points
  dsimp only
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
          obtain ⟨d₁, d₂, -, d₃⟩ := hc
          refine ⟨parcel, key, a0, g0, u0, ⟨_, d₁, by simp⟩, by rw [← d₂]; simp, by simp, ?_, ?_, rfl, d₃⟩
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self
        · cases hp
  · rename_i hC
    refine ⟨List.suffix_refl _, fun e h h' => absurd h h', fun pts hp => ?_⟩
    unfold PtsFacts; rw [if_neg hC]
    simp only [Option.map_eq_some_iff, Option.filter_eq_some_iff] at hp
    obtain ⟨y, ⟨hy, ho⟩, rfl⟩ := hp
    exact ⟨y, hy, by simpa using ho⟩
theorem points_body (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) : AllCalls BodyCall (points (Q := Q) (R := R) ω s x sid M i k w) := by
  unfold points
  dsimp only
  split
  · cases w with
    | none => trivial
    | some w =>
      simp only [Option.elim, hash, look]
      repeat (first | exact AllCalls.pure _ | refine AllCalls.bind (AllCalls.call (fun _ h => h)) fun _ => ?_ | refine AllCalls.bind (AllCalls.call trivial) fun _ => ?_ | refine AllCalls.bind (AllCalls.bind (AllCalls.call (fun _ h => h)) fun _ => AllCalls.call trivial) fun _ => ?_ | trivial)
  · trivial
variable (T : (x : In κ) → x.Out)
theorem bound_of_suffix {l l' : List (Entry κ)} (h : l <:+ l') (b : Bound l') : Bound l := fun a b' d x y => b a b' d (h.subset x) (h.subset y)

/-- A move of a process that has joined a batch. It hashes no list and no first transcript. -/
theorem kept_gen (hν : Function.Injective ν) {s s' : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    (hl : s.log <:+ s'.log) (hnew : ∀ e ∈ s'.log, e ∉ s.log → Universal e →
      ∃ sid V rho t d, e = .datum (.name sid V rho t) d ∧ ∃ k ∈ s'.disk, k.line.name = d ∧ k.line.sid = sid)
    {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) {sid : κ.Digest} {M : Hellos κ} (hb : x.batch = some (sid, M))
    (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') (hs : ∀ c ∈ x.said, c ∈ x'.said)
    {e : List (Share κ)} (hd : s'.disk = s.disk ++ e)
    (hf : s'.first = s.first ∨ ∃ k, ∃ V ∈ x.seen, s'.first = ⟨x.job, x.line, sid, V.V, k⟩ :: s.first)
    {gl} (hgi : s'.gifts = s.gifts ++ gl) (hdi : s'.disclosed = s.disclosed) (hpok : POK s' x → POK s' x')
    (o_disk : Inv ν s → x' ∈ s'.procs → POK s' x' → ∀ k ∈ e, ShareOK s' k)
    (o_gift : x' ∈ s'.procs → POK s' x → ∀ y ∈ gl, GiftOK s' y) : KP F ν T s' := by
  intro hF hB
  have hB0 := bound_of_suffix hl hB
  have I0 := hI hB0
  have hl' : ∀ e ∈ s.log, e ∈ s'.log := fun _ h => hl.subset h
  have hx' := List.mem_of_getElem? hx
  have hb' : x'.batch = some (sid, M) := (hg.2.2.2.2.1 _ hb).1
  have st := stable_set hν I0 hB hl' hx hp hg (fun sid' M' e => by
      rw [hb'] at e; cases e
      obtain ⟨obj, l, -⟩ := I0.joined x hx' _ _ hb; exact ⟨obj, _, by rw [hg.2.1]; exact hl' _ l⟩)
    fun b e => by rw [hb'] at e; cases e; rw [hg.1, hg.2.2.2.1]; exact I0.listed x hx' _ hb
  have pok_x : POK s' x := (I0.pok hx').mono hl' st
  have grow := carried_set hx hp hg hs
  obtain ⟨hon, pok⟩ := procs_set I0 hl' st hx hp hg (by simp [hb']) hd (hpok pok_x)
  have aux' : AuxOK F s' := (hA hB0).next F grow fun _ _ _ _ _ _ _ hm hold => by
    obtain ⟨_, _, _, _, _, h', -⟩ := hnew _ hm hold trivial; cases h'
  obtain ⟨f, hf, o_first⟩ : ∃ f, s'.first = f ++ s.first ∧ ∀ k ∈ f, MarkOK s' k := by
    rcases hf with hf | ⟨k, V, hV, hf⟩
    · exact ⟨[], hf, by simp⟩
    · refine ⟨[_], hf, fun k' hk => ?_⟩
      rw [List.mem_singleton.1 hk]
      exact MarkOK.mono ⟨x, hx', rfl, rfl, by simp [hb], V, hV, _, List.prefix_refl _, (I0.tested x hx' _ hb V hV).1⟩ hl' grow
  refine ⟨inv_later F I0 hB hF hl' grow st hon pok hd hf hgi (dl := []) hdi
    (fun _ _ _ _ _ hm hold => by obtain ⟨_, _, _, _, _, h', -⟩ := hnew _ hm hold trivial; cases h')
    (fun _ _ _ _ _ _ _ hm hold => by obtain ⟨_, _, _, _, _, h', -⟩ := hnew _ hm hold trivial; cases h') aux'
    (fun _ _ _ _ _ hm hold => by obtain ⟨_, _, _, _, _, h', r⟩ := hnew _ hm hold trivial; cases h'; exact r)
    (o_disk I0 (mem_new hx hp) (hpok pok_x)) o_first (o_gift (mem_new hx hp) pok_x) (by simp), aux'⟩
/-- A move that stores nothing, sends no gift and hashes no name. -/
theorem kept_small (hν : Function.Injective ν) {s s' : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    (hl : s.log <:+ s'.log) (hnew : ∀ e ∈ s'.log, e ∉ s.log → ¬ Universal e)
    {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) {sid : κ.Digest} {M : Hellos κ} (hb : x.batch = some (sid, M))
    (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') (hs : ∀ c ∈ x.said, c ∈ x'.said) (hd : s'.disk = s.disk)
    (hf : s'.first = s.first ∨ ∃ k, ∃ V ∈ x.seen, s'.first = ⟨x.job, x.line, sid, V.V, k⟩ :: s.first)
    (hgi : s'.gifts = s.gifts) (hdi : s'.disclosed = s.disclosed) (hpok : POK s' x → POK s' x') : KP F ν T s' :=
  kept_gen F T hν hI hA hl (fun e he hn hu => (hnew e he hn hu).elim) hx hb hp hg hs (e := []) (by simp [hd]) hf (gl := []) (by simp [hgi])
    hdi hpok (by simp) (by simp)
/-- A test that passes. -/
theorem kept_test (hν : Function.Injective ν) {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid : κ.Digest} {M : Hellos κ} (hb : x.batch = some (sid, M))
    (hseen : x.seen = none) {D : Finset (Party p)} {h : Party p → Option (Head κ)}
    {v : Party p → Option (Rows p Fq)} {l : List (Entry κ)} (hl : s.log <:+ l) (hnu : ∀ e ∈ l, e ∉ s.log → ¬ Universal e)
    (hc : x.party ∈ D ∧ x.job.com.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ (v i).isSome else h i = none)
    (hv : ∀ i pts, v i = some pts → ∃ k ∈ h i, PtsFacts s x sid M i k pts l) (d : κ.Digest) (pads : Party p → κ.Key) :
    KP F ν T { s with procs := s.procs.set n { x with points := fun i => (v i).getD 0, pads, seen := some ⟨D, d, [], d⟩ }
                      log := .datum (.first sid x.job.com (count M) D h (F.aux x.named)) d :: l } := by
  intro hF hB
  set x' : Proc κ := { x with points := fun i => (v i).getD 0, pads, seen := some ⟨D, d, [], d⟩ } with ex
  set s' : State κ := { s with procs := s.procs.set n x', log := .datum (.first sid x.job.com (count M) D h (F.aux x.named)) d :: l } with es
  have hp : s'.procs = s.procs.set n x' := rfl
  have sub : ∀ e ∈ l, e ∈ s'.log := fun e h => List.mem_cons_of_mem _ h
  have hl' : ∀ e ∈ s.log, e ∈ s'.log := fun e h => sub e (hl.subset h)
  have hB0 := bound_of_suffix (hl.trans (List.suffix_cons _ _)) hB
  have I0 := hI hB0
  have hx' := List.mem_of_getElem? hx
  have hg : x.Grows x' := Proc.Grows.fresh rfl rfl rfl rfl rfl rfl hseen
  have st := stable_set hν I0 hB hl' hx hp hg (fun sid' M' e => by
      obtain ⟨obj, l, -⟩ := I0.joined x hx' _ _ e; exact ⟨obj, _, hl' _ l⟩) (I0.listed x hx')
  have pok_x : POK s' x := (I0.pok hx').mono hl' st
  have nu (e) (he : e ∈ s'.log) (hn : e ∉ s.log) (hu : Universal e) : e = .datum (.first sid x.job.com (count M) D h (F.aux x.named)) d :=
    (List.mem_cons.1 he).elim id fun he => absurd hu (hnu e he hn)
  have pok' : POK s' x' := by
    refine ⟨pok_x.seated, pok_x.joined, pok_x.listed, fun b hb' V hV => ?_, fun W hW rest r hr => ?_, fun y rest hy => ?_⟩
    · obtain rfl : (sid, M) = b := Option.some.inj (hb.symm.trans hb')
      cases hV
      refine ⟨.nil, hc.1, hc.2.1, h, _, List.mem_cons_self, fun i => ?_⟩
      have ci := hc.2.2 i
      split at ci
      · rename_i hi
        rw [if_pos hi]
        obtain ⟨hM, hvi⟩ := ci
        obtain ⟨pts, hpts⟩ := Option.isSome_iff_exists.1 hvi
        obtain ⟨k, hk, hf⟩ := hv i pts hpts
        refine ⟨hM, k, hk, ?_⟩
        have e : x'.points i = pts := by simp [ex, hpts]
        unfold PtsFacts at hf
        split at hf
        · rename_i hC
          rw [if_pos hC, e]
          obtain ⟨w, key, a, γ, u, ⟨dd, hd1, hd2⟩, f1, f2, f3, f4, f5⟩ := hf
          exact ⟨w, key, a, γ, u, ⟨dd, hd1, sub _ hd2⟩, sub _ f1, sub _ f2, sub _ f3, sub _ f4, f5⟩
        · rename_i hC
          rw [if_neg hC]
          obtain ⟨y, hy, ho⟩ := hf
          obtain ⟨y', hy', e', -⟩ := st _ _ y hy
          exact ⟨y', hy', e'.trans ho⟩
      · rename_i hi; rw [if_neg hi]; exact ci
    · cases hW; simp at hr
    · have := pok_x.said y rest hy
      cases y with
      | vouch V' => obtain ⟨W, hW, -⟩ := this; rw [hseen] at hW; cases hW
      | shares V' d' => obtain ⟨⟨W, hW, -⟩, -⟩ := this; rw [hseen] at hW; cases hW
      | vote => trivial
  have grow := carried_set hx hp hg fun _ h => h
  obtain ⟨hon, pok⟩ := procs_set I0 hl' st hx hp hg (by simp [ex, hb]) (e := []) (by simp [es]) pok'
  have aux' : AuxOK F s' := (hA hB0).next F grow fun _ _ _ _ _ _ _ hm hold => by
    cases nu _ hm hold trivial; exact ⟨x', mem_new hx hp, by simp [ex, hb], rfl⟩
  exact ⟨inv_later F I0 hB hF hl' grow st hon pok (e := []) (by simp [es]) (f := []) rfl (gl := []) (by simp [es]) (dl := []) rfl
    (fun _ _ _ _ _ hm hold => by cases nu _ hm hold trivial)
    (fun _ _ _ _ _ _ _ hm hold => by cases nu _ hm hold trivial; exact ⟨x', mem_new hx hp, by simp [ex, hb], _, rfl, rfl, rfl⟩)
    aux' (fun _ _ _ _ _ hm hold => by cases nu _ hm hold trivial) (by simp) (by simp) (by simp) (by simp), aux'⟩
theorem kp_self {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) : KP F ν T s := fun _ hB => ⟨hI hB, hA hB⟩
theorem fresh_none {l : List (Entry κ)} : ∀ e ∈ l, e ∉ l → ¬ Universal e := fun _ h h' => absurd h h'
theorem fresh_cons {l l' : List (Entry κ)} {a : Entry κ} (ha : ¬ Universal a) (h : ∀ e ∈ l', e ∉ l → ¬ Universal e) :
    ∀ e ∈ a :: l', e ∉ l → ¬ Universal e := fun e he hn => (List.mem_cons.1 he).elim (fun h => h ▸ ha) fun he => h e he hn
theorem POK.here {s : State κ} {x : Proc κ} (h : POK s x) {b} (hb : x.batch = some b) {V : Seen κ} (hV : x.seen = some V) :
    ∃ W ∈ x.seen, x.seen.elim [] (·.rest) <+: W.rest ∧ Chain s.log W.head (x.seen.elim [] (·.rest)) V.V :=
  ⟨V, hV, by simp [hV], by simpa [hV] using (h.tested _ hb _ hV).1⟩
theorem step_kept (hν : Function.Injective ν) (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ)
    (mv : Move κ) (s : State κ) (z : σ) (hx : s.procs[n]? = some x) (hb : x.batch = some (sid, M))
    (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) :
    Leaves (fun r => KP F ν T { r.1.2.1 with log := r.2 }) ((step F Γ H E hook ω n x sid M mv s z).serve (resolve F) s.log) := by
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · -- vote
    refine lv_pure ?_
    dsimp only
    split
    · exact kp_self F T hI hA
    · exact kept_small F T hν hI hA (List.suffix_refl _) fresh_none hx hb rfl (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (fun _ => List.mem_cons_of_mem _) rfl (.inl rfl) rfl rfl fun h => h.said_cons (.vote, _) trivial true
  · -- disclose
    refine lv_pure ?_
    dsimp only
    split
    · intro hF hB
      obtain ⟨I0, A0⟩ := kp_self F T hI hA hF hB
      have hm : s.member sid x.party = some (x, n) := member_of_unique (fun _ _ _ _ hy hy' e _ b b' => unique_of hν hB
        (fun m y hy => (I0.honest m y hy).2.1) (fun y hy sid M hb => (I0.joined y hy sid M hb).imp fun _ h => ⟨_, h.1⟩) I0.listed hy hy' e b b')
        hx (by simp [hb])
      have hd' : ∀ i sid', (i, sid') ∈ (num x.job.com x.party, sid) :: s.disclosed → ∃ j, ∃ y ∈ s.member sid' j, i = num y.1.job.com j := by
        intro j sid' h
        rcases List.mem_cons.1 h with h | h
        · cases h; exact ⟨_, _, hm, rfl⟩
        · exact I0.disclosed j sid' h
      exact ⟨{ I0 with disclosed := hd' }, A0⟩
    · exact kp_self F T hI hA
  · -- the move `test`
    split
    · exact lv_pure (kp_self F T hI hA)
    · rename_i D h w pads hns
      have hseen : x.seen = none := by simpa using fun e => hns (Or.inr e)
      rw [Common.serve_seq]
      refine lv_bind' (lv_and (each_facts F _ (fun i o l => ∀ pts, o = some pts → ∃ k ∈ h i, PtsFacts s x sid M i k pts l)
        (fun i b l l' hb' hl => fun pts hp => (hb' pts hp).imp fun k ⟨hk, hf⟩ => ⟨hk, hf.mono hl⟩) (fun i l => ?_) s.log)
        (safe_log F _ (AllCalls.each fun i => ?_) s.log)) fun r ⟨⟨hr1, hr2⟩, hr3⟩ => ?_
      · generalize hi : Option.filter _ (h i) = o
        cases o with
        | none => exact ⟨List.suffix_refl _, fun pts hp => by cases hp⟩
        | some k =>
          exact lv_mono (points_facts F ω s x sid M i k (w i) l) fun r hr =>
            ⟨hr.1, fun pts hp => ⟨k, (Option.filter_eq_some_iff.1 hi).1, hr.2.2 pts hp⟩⟩
      · generalize Option.filter _ (h i) = o
        cases o with
        | none => trivial
        | some k => exact points_body ..
      · split
        · rename_i hc
          simp only [Common.serve_map, hash, Common.serve_call, resolve, bind_map_left, Function.comp_def, Functor.map_map]
          exact lv_map fun d => kept_test F T hν hI hA hx hb hseen hr3.1 hr3.2 hc (fun i pts hp => hr2 i pts hp) d pads
        · exact lv_pure (kept_small F T hν hI hA hr3.1 hr3.2 hx hb rfl (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ h => h)
            rfl (.inl rfl) rfl rfl fun hp => hp.halt)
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
            exact kept_small F T hν hI hA hr.1 hr.2 hx hb (set_self hx).symm (.refl x) (fun _ h => h) rfl (.inl rfl) rfl rfl id
        · exact lv_pure (kp_self F T hI hA)
      all_goals
        repeat' (first | (simp only [Common.serve_seq, Common.serve_map, Common.serve_pure, Common.serve_call, hash, look, resolve, pure_bind, bind_pure_comp, Functor.map_map, map_pure, bind_map_left, Function.comp_def, Bool.false_eq_true, if_false, if_true]) | (refine lv_bind' (hook_log F _ _) fun r hr => ?_; obtain ⟨⟨v', z'⟩, l'⟩ := r; dsimp only at hr; subst hr) | (refine lv_bind' (bodies_log F _ _) fun r hbody => ?_) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | split | dsimp only)
      all_goals
        first
        | exact kp_self F T hI hA
        | exact kept_small F T hν hI hA hbody.1 hbody.2 hx hb (set_self hx).symm (.refl x) (fun _ h => h) rfl (.inl rfl) rfl rfl id
        | exact kept_small F T hν hI hA (hbody.1.trans (List.suffix_cons _ _)) (fresh_cons id hbody.2) hx hb rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ h => h) rfl (.inl rfl) rfl rfl
            (fun h => h.next hV _ _ List.mem_cons_self (fun r e => by cases e) (h.tested _ hb _ hV).1)
        | exact kept_small F T hν hI hA (List.suffix_cons _ _) (fresh_cons id fresh_none) hx hb rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ h => h) rfl (.inl rfl) rfl rfl
            (fun h => h.next hV _ _ List.mem_cons_self (fun r e => by cases e) (h.tested _ hb _ hV).1)
        | exact kept_small F T hν hI hA ((List.suffix_cons _ _).trans (List.suffix_cons _ _)) (fresh_cons id (fresh_cons id fresh_none)) hx hb rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ h => h) rfl (.inl rfl) rfl rfl
            (fun h => h.next hV _ _ List.mem_cons_self (fun r e => by cases e; exact List.mem_cons_of_mem _ List.mem_cons_self)
              (h.tested _ hb _ hV).1)
        | exact kept_small F T hν hI hA (List.suffix_refl _) fresh_none hx hb rfl
            (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ => List.mem_cons_of_mem _) rfl (.inl rfl) rfl rfl
            (fun h => h.said_cons (.vouch _, _) (h.here hb hV) x.halted)
        | exact kept_small F T hν hI hA (List.suffix_cons _ _) (fresh_cons id fresh_none) hx hb rfl
            (Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ => List.mem_cons_of_mem _) rfl
            (by first | exact .inl rfl | exact .inr ⟨_, _, hV, rfl⟩) rfl rfl
            (fun h => h.said_cons (.shares _ _, _) ⟨h.here hb hV, _, List.mem_cons_self⟩ x.halted)
        | exact kept_small F T hν hI hA ((List.suffix_cons _ _).trans (List.suffix_cons _ _)) (fresh_cons id (fresh_cons id fresh_none)) hx hb rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ => List.mem_cons_of_mem _) rfl
            (by first | exact .inl rfl | exact .inr ⟨_, _, hV, rfl⟩) rfl rfl
            (fun h => (h.said_cons (.shares _ _, _) ⟨h.here hb hV, _, List.mem_cons_of_mem _ List.mem_cons_self⟩ x.halted).next hV _ _
              List.mem_cons_self (fun r e => by cases e) (h.tested _ hb _ hV).1)
        | exact kept_gen F T hν hI hA ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
            (fun e he hn hu => (fresh_cons id (fresh_cons id fresh_none) e he hn hu).elim) hx hb rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ => List.mem_cons_of_mem _) (e := []) (List.append_nil _).symm
            (by first | exact .inl rfl | exact .inr ⟨_, _, hV, rfl⟩) (gl := [_]) rfl rfl
            (fun h => (h.said_cons (.shares _ _, _) ⟨h.here hb hV, _, List.mem_cons_of_mem _ List.mem_cons_self⟩ x.halted).next hV _ _
              List.mem_cons_self (fun r e => by cases e) (h.tested _ hb _ hV).1) (fun _ _ _ _ h => by cases h)
            (fun hm h y hy => by
              rw [List.mem_singleton.1 hy]
              exact ⟨_, hm, rfl, ⟨_, _, ‹_›⟩, by simp [hb], _, rfl, _, _, List.prefix_refl _, (h.tested _ hb _ hV).1, by simp [hV],
                List.mem_cons_of_mem _ List.mem_cons_self⟩)
        | exact kept_gen F T hν hI hA ((hbody.1.trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _))
            (fun e he hn hu => (List.mem_cons.1 he).elim
              (fun h => ⟨_, _, _, _, _, h, _, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩)
              fun he => (fresh_cons id hbody.2 e he hn hu).elim) hx hb rfl
            (Proc.Grows.next hV _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun _ h => h) (e := [_]) rfl (.inl rfl) (gl := [])
            (List.append_nil _).symm rfl
            (fun h => h.next hV _ _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun r e => by cases e) (h.tested _ hb _ hV).1)
            (fun I0 hm h k' hk => by
              rw [List.mem_singleton.1 hk]
              have hj := congrArg Prod.snd ‹(_, x.job) = _›
              dsimp only at hj
              have hs := h.seated.2.2.1
              exact ⟨(I0.honest n x hx).1, by rw [show Face.job _ = _ from hj] at hs; exact hs, List.mem_cons_self, _, hm, rfl, hj, by simp [hb],
                _, rfl, _, List.prefix_refl _, (h.tested _ hb _ rfl).1⟩)
            (fun _ _ _ h => by cases h)
    · exact lv_pure (kp_self F T hI hA)
end Gyre.Records.Late
