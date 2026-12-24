import Gyre.Records.Late.Proof.KeepInv
/-! # Honest parties hash data of the right form -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
variable {p : Setup} {κ : Kinds p} {Q σ : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The log has the right form, and each process holds what keeps it so. -/
structure InShape (s : State κ) : Prop where
  shaped : Shaped F s
  procs : ∀ x ∈ s.procs, F.good x.job ∧ x.job.com.Ok ∧ (x.line.isSome ↔ x.job.name.isSome) ∧
    ∀ b ∈ x.batch, (∀ i, (b.2 i).isSome → i ∈ x.job.com.members) ∧ ∃ o key, .datum (.list x.job b.2 o key) b.1 ∈ s.log
theorem inShape_empty : InShape F (.empty : State κ) := ⟨⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h)⟩, fun _ h => (by cases h)⟩

/-! ## Calls that keep the form of a log -/
def ShapedLog (l : List (Entry κ)) : Prop := (∀ a d, .datum a d ∈ l → a.Wf F) ∧ ∀ sid c m D h u d, .datum (.first sid c m D h u) d ∈ l →
  ∃ job M o key, .datum (.list job M o key) sid ∈ l ∧ c = job.com ∧ m = count M
/-- The datum has the right form, and a first transcript has its list in `l`. -/
def Apt (l : List (Entry κ)) : Q ⊕ Datum κ ⊕ In κ → Prop
  | .inr (.inl a) => a.Wf F ∧ ∀ sid c m D h u, a = .first sid c m D h u →
      ∃ job M o key, .datum (.list job M o key) sid ∈ l ∧ c = job.com ∧ m = count M
  | _ => True
theorem ShapedLog.datum {l₀ l : List (Entry κ)} {a d} (h : ShapedLog F l) (hl : l₀ <:+ l) (ha : Apt (Q := Q) F l₀ (.inr (.inl a))) :
    ShapedLog F (.datum a d :: l) := by
  refine ⟨fun b e hb => ?_, fun sid c m D g u e hb => ?_⟩
  · rcases List.mem_cons.1 hb with hb | hb
    · cases hb; exact ha.1
    · exact h.1 _ _ hb
  · rcases List.mem_cons.1 hb with hb | hb
    · cases hb
      obtain ⟨job, M, o, key, r, e⟩ := ha.2 _ _ _ _ _ _ rfl
      exact ⟨job, M, o, key, List.mem_cons_of_mem _ (hl.subset r), e⟩
    · obtain ⟨job, M, o, key, r, e⟩ := h.2 _ _ _ _ _ _ _ hb
      exact ⟨job, M, o, key, List.mem_cons_of_mem _ r, e⟩
theorem ShapedLog.read {l : List (Entry κ)} {x y} (h : ShapedLog F l) : ShapedLog F (.read x y :: l) := by
  refine ⟨fun b e hb => h.1 b e (by simpa using hb), fun sid c m D g u e hb => ?_⟩
  obtain ⟨job, M, o, key, r, e⟩ := h.2 sid c m D g u e (by simpa using hb)
  exact ⟨job, M, o, key, List.mem_cons_of_mem _ r, e⟩
theorem apt_log {α : Type} {l : List (Entry κ)} {c : Act κ Q R α} (hc : AllCalls (Apt F l) c) (h : ShapedLog F l) :
    Leaves (fun r => l <:+ r.2 ∧ ShapedLog F r.2) (c.serve (resolve F) l) := by
  refine AllCalls.serve_inv (I := fun l' => l <:+ l' ∧ ShapedLog F l') (resolve F) (fun x l' hx hl => ?_) hc ⟨List.suffix_refl _, h⟩
  rcases x with a | a | a
  · exact lv_map fun _ => hl
  · exact lv_map fun _ => ⟨hl.1.trans (List.suffix_cons _ _), hl.2.datum F hl.1 hx⟩
  · refine lv_map fun _ => ?_
    dsimp only; split
    · exact hl
    · exact ⟨hl.1.trans (List.suffix_cons _ _), hl.2.read F⟩
theorem AllCalls.bind' {X α β : Type} {Y : X → Type} {P : X → Prop} {P' : α → Prop} {c : Prog X Y α} {f : α → Prog X Y β}
    (hc : AllCalls P c) (hl : Leaves P' c) (hf : ∀ a, P' a → AllCalls P (f a)) : AllCalls P (c >>= f) := by
  induction c with
  | ret a => exact hf a hl
  | draw l k ih => exact fun b => ih b (hc b) (hl b)
  | ask x k ih => exact ⟨hc.1, fun r => ih r (hc.2 r) (hl r)⟩
theorem lv_all {X α : Type} {Y : X → Type} {n : ℕ} {f : Fin n → Prog X Y α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [Common.each_succ]
    refine lv_bind' (h 0) fun a ha => lv_bind' (ih fun i => h i.succ) fun v hv => lv_pure fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hv j
theorem lv_true {X α : Type} {Y : X → Type} {P : α → Prop} (c : Prog X Y α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
variable {l : List (Entry κ)}
theorem apt_hash {a : Datum κ} (h : a.Wf F) (h' : ∀ sid c m D h u, a ≠ .first sid c m D h u) : AllCalls (Apt F l) (hash (Q := Q) (R := R) a) :=
  AllCalls.call ⟨h, fun _ _ _ _ _ _ e => (h' _ _ _ _ _ _ e).elim⟩
theorem apt_look (x : In κ) : AllCalls (Apt F l) (look (Q := Q) (R := R) x) := AllCalls.call trivial
theorem apt_hook {β : Type} (c : Prog Q R β) :
    AllCalls (Apt F l) (c.via fun a => call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inl a)) := by
  induction c with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask a k ih => exact ⟨trivial, ih⟩
theorem apt_part (x : Proc κ) (sid V : κ.Digest) (G : Finset (Party p)) (u : κ.Slot) (a : Fq) :
    AllCalls (Apt F l) (part (Q := Q) (R := R) x sid V G u a) :=
  AllCalls.bind (apt_hash F (by exact trivial) (by exact nofun)) fun _ => AllCalls.foldlM (fun _ _ _ => AllCalls.map _ (apt_look F _)) _
theorem apt_points (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) (h : ∃ m ≤ p.T, κ.sized m k.digests) : AllCalls (Apt F l) (points (Q := Q) (R := R) ω s x sid M i k w) := by
  unfold points
  dsimp only
  split
  · cases w with
    | none => trivial
    | some w =>
      exact .bind (apt_hash F (by exact trivial) (by exact nofun)) fun _ => .bind (apt_look F _) fun _ => .bind (apt_look F _) fun _ =>
        .bind (apt_hash F (by exact h) (by exact nofun)) fun _ => .bind (apt_look F _) fun _ => trivial
  · trivial
theorem count_le {c : Committee p} (hc : c.Ok) {M : Hellos κ} (h : ∀ i, (M i).isSome → i ∈ c.members) : count M ≤ p.T :=
  (card_le_card fun i hi => h i (mem_filter.1 hi).2).trans hc.1

/-! ## Steps -/
theorem apt_step (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (mv : Move κ) (s : State κ) (z : σ)
    (hc : x.job.com.Ok) (hM : ∀ i, (M i).isSome → i ∈ x.job.com.members) (hl : ∃ o key, .datum (.list x.job M o key) sid ∈ l) :
    AllCalls (Apt F l) (step F Γ H E hook ω n x sid M mv s z) := by
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · trivial
  · trivial
  · split
    · trivial
    · rename_i D h w pads _
      refine AllCalls.bind' (AllCalls.each fun i => ?_) (lv_all (P := fun i o => o.isSome → ∃ k ∈ h i,
        κ.sized (count M) k.digests ∧ ∀ e, x.job.com.f < e.val → k.sums e = 0) fun i => ?_) fun v hv => ?_
      · generalize hi : Option.filter _ (h i) = o
        cases o with
        | none => trivial
        | some k => exact apt_points F _ _ _ _ _ _ _ _ ⟨_, count_le hc hM, (of_decide_eq_true (Option.filter_eq_some_iff.1 hi).2).2.1⟩
      · generalize hi : Option.filter _ (h i) = o
        cases o with
        | none => exact nofun
        | some k => exact lv_true _ fun _ _ => ⟨k, (Option.filter_eq_some_iff.1 hi).1, (of_decide_eq_true (Option.filter_eq_some_iff.1 hi).2).2⟩
      · split
        · rename_i hD
          have inD (i) (hi : i ∈ D) : (M i).isSome ∧ (v i).isSome := by simpa only [if_pos hi] using hD.2.2 i
          have iff (i) : (h i).isSome ↔ i ∈ D := ⟨fun hi => by_contra fun hn => by
            have : h i = none := by simpa only [if_neg hn] using hD.2.2 i
            simp [this] at hi, fun hi => let ⟨k, hk, _⟩ := hv i (inD i hi).2; Option.isSome_of_mem hk⟩
          refine AllCalls.map _ (AllCalls.call ⟨⟨hc, count_le hc hM, fun i hi => hM i (inD i hi).1, iff, fun i k hk => ?_⟩, ?_⟩)
          · obtain ⟨k', hk', r⟩ := hv i (inD i ((iff i).1 (Option.isSome_of_mem hk))).2
            cases hk.symm.trans hk'; exact r
          · rintro _ _ _ _ _ _ ⟨⟩
            obtain ⟨o, key, r⟩ := hl
            exact ⟨_, _, o, key, r, rfl, rfl⟩
        · trivial
  · repeat' (first | exact AllCalls.pure _ | exact apt_hash F (by exact trivial) (by exact nofun) | exact apt_look F _ | exact apt_hook F _ | exact apt_part .. | refine AllCalls.map _ ?_ | refine AllCalls.each fun _ => ?_ | refine AllCalls.mapM fun _ _ => ?_ | refine AllCalls.bind ?_ fun _ => ?_ | split | dsimp only)
theorem same_set {t : List (Proc κ)} {n : ℕ} {x y : Proc κ} (hx : t[n]? = some x) (h : y.job = x.job ∧ y.line = x.line ∧ y.batch = x.batch) :
    ∀ z ∈ t.set n y, ∃ x ∈ t, z.job = x.job ∧ z.line = x.line ∧ z.batch = x.batch := fun z hz =>
  (mem_set hx hz).elim (fun e => ⟨x, List.mem_of_getElem? hx, e ▸ h⟩) fun ⟨_, _, hm⟩ => ⟨z, List.mem_of_getElem? hm, rfl, rfl, rfl⟩
theorem step_same (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (mv : Move κ) (s : State κ) (z : σ)
    (hx : s.procs[n]? = some x) : Leaves (fun y => ∀ z ∈ y.2.1.procs, ∃ x ∈ s.procs, z.job = x.job ∧ z.line = x.line ∧ z.batch = x.batch)
      (step F Γ H E hook ω n x sid M mv s z) := by
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  all_goals
    repeat' (first | (simp only [Functor.map_map, bind_map_left, pure_bind, Bool.false_eq_true, if_false, if_true, Function.comp_def]) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | split | dsimp only)
  all_goals first | exact fun z hz => ⟨z, hz, rfl, rfl, rfl⟩ | exact same_set hx ⟨rfl, rfl, rfl⟩
/-- Processes with the jobs, lines and batches of earlier ones, over a longer log of the right form. -/
theorem InShape.next {s t : State κ} (h : InShape F s) (hl : s.log <:+ t.log) (ht : ShapedLog F t.log)
    (hp : ∀ z ∈ t.procs, ∃ x ∈ s.procs, z.job = x.job ∧ z.line = x.line ∧ z.batch = x.batch) : InShape F t := by
  refine ⟨ht, fun z hz => ?_⟩
  obtain ⟨x, hx, e1, e2, e3⟩ := hp z hz
  obtain ⟨a, b, c, d⟩ := h.procs x hx
  rw [e1, e2, e3]
  exact ⟨a, b, c, fun y hy => ⟨(d y hy).1, (d y hy).2.imp fun _ ⟨key, r⟩ => ⟨key, hl.subset r⟩⟩⟩
theorem shaped_drive (hook : Hook κ Q R σ) (ω : Draws κ) (mv : Move κ) (s : State κ) (z : σ) (h : InShape F s) :
    Leaves (fun r => InShape F { r.1.2.1 with log := r.2 }) ((drive F Γ H E hook ω mv s z).serve (resolve F) s.log) := by
  unfold drive
  split
  · refine lv_pure ?_
    dsimp only
    split_ifs with hc hlen
    · refine ⟨h.shaped, fun y hy => (List.mem_append.1 hy).elim (h.procs y) fun hy => ?_⟩
      rw [List.mem_singleton.1 hy]
      refine ⟨hc.2.2.1, hc.2.2.2.1, ⟨fun e => ?_, fun e => let ⟨_, ha, _⟩ := hc.2.2.2.2.2.2.2 e; Option.isSome_of_mem ha⟩, nofun⟩
      rw [Option.isSome_map] at e
      exact Option.isSome_of_isSome_bind e
    · exact absurd hc.2.1 hlen
    · exact h
  · split
    · split
      · simp only [settle, Common.serve_map, hash, Common.serve_call, resolve, Function.comp_def, Functor.map_map]
        exact lv_map fun a => h.next F (List.suffix_cons _ _) (ShapedLog.datum (Q := Q) F h.shaped (List.suffix_refl _) ⟨trivial, nofun⟩)
          fun z hz => ⟨z, hz, rfl, rfl, rfl⟩
      · exact lv_pure h
    · exact lv_pure h
  · rename_i n M obj d x hx
    dsimp only
    split
    · rename_i hc
      obtain ⟨a, b, c, -⟩ := h.procs x (List.mem_of_getElem? hx)
      repeat' (first | (simp only [Common.serve_seq, Common.serve_map, Common.serve_pure, Common.serve_call, hash, look, resolve, pure_bind, bind_pure_comp, Functor.map_map, map_pure, bind_map_left, Function.comp_def]) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | dsimp only)
      refine ⟨ShapedLog.read F (ShapedLog.datum (Q := Q) F (ShapedLog.datum (Q := Q) F h.shaped (List.suffix_refl _)
        ⟨⟨a, b, hc.2.2.1, fun y hy => ⟨(hc.2.2.2.2.2.2.1 y hy).1, (hc.2.2.2.2.2.2.1 y hy).2.1⟩, by rw [Face.named, Option.isSome_map]; exact c⟩, nofun⟩)
        (List.suffix_refl _) ⟨⟨_, count_le b hc.2.2.1, hc.2.2.2.2.2.2.2⟩, nofun⟩), fun y hy => ?_⟩
      rcases mem_set hx hy with rfl | ⟨m, -, hm⟩
      · refine ⟨a, b, c, ?_⟩
        rintro _ ⟨⟩
        exact ⟨hc.2.2.1, _, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · obtain ⟨a', b', c', d'⟩ := h.procs y (List.mem_of_getElem? hm)
        exact ⟨a', b', c', fun u hu => ⟨(d' u hu).1, (d' u hu).2.imp fun _ ⟨key, r⟩ =>
          ⟨key, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r))⟩⟩⟩
    · exact lv_pure h
  · rename_i x _ _ _ hx
    cases hb : x.batch with
    | none => exact lv_pure h
    | some b =>
      obtain ⟨-, hc, -, d⟩ := h.procs x (List.mem_of_getElem? hx)
      exact lv_mono (lv_and (apt_log F (apt_step F Γ H E hook ω.1 _ x b.1 b.2 _ s z hc (d b hb).1 (d b hb).2) h.shaped)
        (lv_serve (step_same F Γ H E hook ω.1 _ x b.1 b.2 _ s z hx) _ _)) fun r hr => h.next F hr.1.1 hr.1.2 hr.2
  · exact lv_pure h
/-- Each call keeps the form, whatever the oracles reply. -/
theorem shaped_answer (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ) (s : State κ × σ) (h : InShape F s.1) :
    Leaves (fun y => InShape F y.2.1) (answer F Γ H E hook ω x s) := by
  unfold answer
  split
  · split
    · exact lv_map fun _ => h
    · exact lv_pure h
  · exact lv_map fun _ => h
  · exact lv_map' (shaped_drive F Γ H E hook ω _ _ _ h) fun _ hr => hr
/-- Each call on a fixed table keeps the form. -/
theorem shaped_kept (T : (x : In κ) → x.Out) (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ) (s : State κ × σ) (h : InShape F s.1) :
    Leaves (fun y => InShape F y.2.1) (hostL F Γ H E T hook ω x s) := lv_via (shaped_answer F Γ H E hook ω x s h) _
/-- If data with one digest are alike, they are equal. -/
theorem bound_of_shaped {s : State κ} (h : Shaped F s)
    (alike : ∀ a b d, .datum a d ∈ s.log → .datum b d ∈ s.log → a.Wf F → b.Wf F → a.Alike b) : Bound s.log := by
  intro a b d ha hb
  rcases alike a b d ha hb (h.1 _ _ ha) (h.1 _ _ hb) with e | ⟨sid, c, m, D, g, u, c', m', D', g', u', rfl, rfl, ne⟩
  · exact e
  · obtain ⟨job, M, o, key, r, rfl, rfl⟩ := h.2 _ _ _ _ _ _ _ ha
    obtain ⟨job', M', o', key', r', rfl, rfl⟩ := h.2 _ _ _ _ _ _ _ hb
    rcases alike _ _ _ r r' (h.1 _ _ r) (h.1 _ _ r') with e | ⟨_, _, _, _, _, _, _, _, _, _, _, e, -⟩
    · cases e; exact absurd rfl ne
    · cases e
end Gyre.Records.Late
