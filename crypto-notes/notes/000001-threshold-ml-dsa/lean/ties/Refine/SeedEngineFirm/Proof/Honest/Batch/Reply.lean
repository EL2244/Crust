import Refine.SeedEngineFirm.Proof.Honest.Batch.Traced
/-! # Honest batches: the replies of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Parts
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem operand_bit local_bit)
open Refine.SeedEngineFirm.Proof.Safe (batch_of flows moves mem_moves has_public public_in link_ok now_eq no_second bang_set bang_sub)
open Rows (linear_congr add_left allDrawn_eq drawnAt halts_loop Fed coefficient_lt formed_eq formable_fed)
variable {P : Plan} {j d p w : ℕ} {y m : Mem} {e : Vec} {E : ℕ → Vec} {l : List ℕ}

/-- A reply moves a mask into its wire. -/
def move (E : ℕ → Vec) (v : ℕ → Vec) (b : ℕ × ℕ × ℕ) : ℕ → Vec := update (update v b.2.2 .none) b.2.1 ((v b.2.2).add (E b.1))
theorem last_wins (S : ℕ → Prop) (v : ℕ → Vec) (L : List (ℕ × ℕ × ℕ)) (h : ∀ b ∈ L, S b.2.1 ∧ ¬ S b.2.2) (nd : (L.map (·.2.2)).Nodup) :
    (∀ w, (∀ b ∈ L, b.2.1 ≠ w) → L.foldl (move E) v w = .none ∨ L.foldl (move E) v w = v w) ∧
    (∀ w, (∀ b ∈ L, b.2.1 ≠ w ∧ b.2.2 ≠ w) → L.foldl (move E) v w = v w) ∧
    ∀ w b, (L.filter (·.2.1 = w)).getLast? = some b → L.foldl (move E) v w = (v b.2.2).add (E b.1) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨fun _ _ => .inr rfl, fun _ _ => rfl, nofun⟩
  | append_singleton L c ih =>
    rw [List.map_append, List.nodup_append] at nd
    obtain ⟨i1, i2, i3⟩ := ih (fun b hb => h b (by simp [hb])) nd.1
    have hc := h c (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    generalize List.foldl (move E) v L = z at *
    refine ⟨fun w ⟨a, b⟩ => ?_, fun w ⟨⟨a, b⟩, a', b'⟩ => ?_, fun w b q => ?_⟩
    · rw [move, update_of_ne b.symm]
      by_cases t : w = c.2.2
      exacts [.inl (t ▸ update_self ..), update_of_ne t (β := fun _ => Vec) .. ▸ i1 w a]
    · rw [move, update_of_ne b.symm, update_of_ne b'.symm, i2 w fun u hu => ⟨a u hu, a' u hu⟩]
    · rw [List.filter_append, List.getLast?_append] at q
      by_cases t : c.2.1 = w
      · obtain rfl : c = b := by simpa [t] using q
        rw [move, t, update_self, i2 c.2.2 fun u hu => ⟨fun s => hc.2 (s ▸ (h u (by simp [hu])).1),
          nd.2.2 _ (List.mem_map_of_mem hu) _ (by simp)⟩]
      · replace q : (L.filter (·.2.1 = w)).getLast? = some b := by simpa [t] using q
        obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getLast? q)
        rw [move, update_of_ne (Ne.symm t), update_of_ne fun s : w = c.2.2 => hc.2 (s ▸ of_decide_eq_true m2 ▸ (h b (by simp [m1])).1), i3 w b q]
theorem flat_filter {α β : Type} {l : List α} {R : α → Bool} {g : α → List β} (h : ∀ a ∈ l, R a = false → g a = []) :
    (l.filter R).flatMap g = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun b hb => h b (by simp [hb])
    cases c : R a <;> simp [c, this, h a (by simp)]
theorem kept_moves (S : StepOk P p) : keptBy (step P p) = (moves (step P p)).map fun a => (a.2.val, a.1.val) := by
  have : (step P p).also.val = [] ∨ ∃ a o, (step P p).mask = some a ∧ (step P p).out = some o := by
    refine or_iff_not_imp_left.2 fun c => ?_
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
    exact Safe.masked_of S (.inl (S.2.2.2.2.2.2.2.2.2.2.2.1.2 a ha).1)
  unfold keptBy moves
  rcases this with c | ⟨a, o, c, c'⟩
  · rw [c]; cases (step P p).mask <;> cases (step P p).out <;> rfl
  · simp [c, c']
theorem mask_kind (S : StepOk P p) {a} (ha : a ∈ moves (step P p)) : SeedEngineFirm.IsDrawn P a.1.val ∨ ∃ b, (node P a.1.val).op = .Low b := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, al, ma, _⟩ := S
  exact (mem_moves.1 ha).elim (fun t => (ma _ t.1).2) fun t => .inl (al.2 a t.2.2).2.2.2.2.1
/-- The masks and wires of some places. -/
def moved (P : Plan) (l : List ℕ) : List (ℕ × ℕ × ℕ) := l.flatMap fun p => (keptBy (step P p)).map (p, ·)
theorem mem_moved (F : Framed P) (hl : ∀ p ∈ l, p < P.steps.val.length) {b} :
    b ∈ moved P l ↔ b.1 ∈ l ∧ ∃ a ∈ moves (step P b.1), b.2 = (a.2.val, a.1.val) := by
  simp only [moved, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨p, hp, a, ha, e⟩ => e ▸ ⟨hp, by simpa [kept_moves (F.steps p (hl p hp)), eq_comm] using ha⟩,
    fun ⟨hp, a, ha, e⟩ => ⟨_, hp, _, by rw [kept_moves (F.steps _ (hl _ hp))]; exact List.mem_map_of_mem ha, by rw [← e]⟩⟩
/-- The memory after the replies E to some places. -/
def shown' (P : Plan) (E : ℕ → Vec) (l : List ℕ) (m : Mem) : Mem := l.foldl (fun m p => shows P p (E p) m) m
theorem shows_publics : (shows P p e m).publics = put (step P p).public e m.publics := by
  simp only [shows]
  congr 1
  exact List.foldlRecOn (motive := fun a : Mem => a.publics = m.publics) _ _ rfl fun c hc a ha => hc
theorem shown_points (F : Framed P) (b : P.run = false) (hl : ∀ p ∈ l, p < P.steps.val.length) :
    (shown' P E l m).points = (moved P l).foldl (move E) m.points := by
  rw [moved, List.foldl_flatMap, shown']
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih fun q hq => hl q (by simp [hq]), kept_moves (F.steps p (hl p (by simp))), List.map_map, List.foldl_map]
    congr 1
    simp only [shows, b, Bool.false_eq_true, if_false]
    change (List.foldl _ m (moves (step P p))).points = _
    generalize moves (step P p) = L
    induction L generalizing m with
    | nil => rfl
    | cons a L ih => exact ih
theorem shown_values (w) : (shown' P E l m).values w = m.values w ∨ (shown' P E l m).values w = .none ∧ ∃ p ∈ l, ∃ a ∈ moves (step P p), a.1.val = w := by
  refine List.foldlRecOn (motive := fun z : Mem => z.values w = m.values w ∨ z.values w = .none ∧ ∃ p ∈ l, ∃ a ∈ moves (step P p), a.1.val = w)
    _ _ (.inl rfl) fun z hz p hp => ?_
  simp only [shows]
  change (List.foldl _ z (moves (step P p))).values w = _ ∨ (List.foldl _ z (moves (step P p))).values w = _ ∧ _
  refine List.foldlRecOn (motive := fun z : Mem => z.values w = m.values w ∨ z.values w = .none ∧ ∃ p ∈ l, ∃ a ∈ moves (step P p), a.1.val = w)
    _ _ hz fun z hz a ha => ?_
  by_cases t : w = a.1.val
  · exact .inr ⟨t ▸ update_self .., p, hp, a, ha, t.symm⟩
  · simpa only [update_of_ne t] using hz
theorem shown_other {u} (h : ∀ p ∈ l, ∀ a ∈ (step P p).public, a.val ≠ u) : (shown' P E l m).publics u = m.publics u := by
  refine List.foldlRecOn (motive := fun z : Mem => z.publics u = m.publics u) _ _ rfl fun z hz p hp => ?_
  rw [shows_publics, ← hz]
  cases q : (step P p).public
  exacts [rfl, update_of_ne (h p hp _ q).symm ..]
theorem shown_reply (F : FirmOk P) (hl : ∀ p ∈ l, p < P.steps.val.length) (hp : p ∈ l) {u} (hu : (step P p).public = some u) :
    (shown' P E l m).publics u.val = E p := by
  induction l using List.reverseRecOn with
  | nil => cases hp
  | append_singleton l q ih =>
    rw [shown', List.foldl_append, List.foldl_cons, List.foldl_nil, shows_publics]
    by_cases t : p = q
    · subst t; rw [hu]; exact update_self ..
    · refine Eq.trans ?_ (ih (fun a ha => hl a (by simp [ha])) (by simpa [t] using hp))
      cases c : (step P q).public with
      | none => rfl
      | some v => exact update_of_ne (fun s : u.val = v.val => t ((F.fresh p (hl p hp) u hu).2 q (hl q (by simp)) (UScalar.eq_of_val_eq s ▸ c)).symm) ..
/-- Replies to places of the next round keep the public vectors that stand. -/
theorem shown_keeps (F : FirmOk P) {c} (S : Sound P j y c d m) (hl : ∀ p ∈ l, p < P.steps.val.length ∧ (step P p).round.val = d + 1) {u}
    (t : (m.publics u).There ∨ (shown P u).given) : (shown' P E l m).publics u = m.publics u := shown_other fun p hp a ha q => by
  subst q
  rcases t with t | t
  · have := S.replies p (hl p hp).1 a ha t
    have := (hl p hp).2
    omega
  · simp [(F.fresh p (hl p hp).1 a ha).1] at t
theorem shown_moves (F : FirmOk P) (b : P.run = false) (hd : d < rounds P) (hE : ∀ p ∈ places P (d + 1), (E p).There) :
    Moves P j y (d + 1) d (d + 1) (d + 1) m (shown' P E (places P (d + 1)) m) := fun S => by
  have mem {p : ℕ} := F.mem_places (r := d + 1) (by omega) hd (p := p)
  have hl : ∀ p ∈ places P (d + 1), p < P.steps.val.length := fun p hp => (mem.1 hp).1
  have G := flows F
  have inl {b} := mem_moved F.toFramed hl (b := b)
  obtain ⟨i1, i2, i3⟩ := last_wins (E := E) (fun w => (node P w).op = .Shown) m.points (moved P (places P (d + 1))) (fun b hb => by
    obtain ⟨hp, a, ha, e⟩ := inl.1 hb
    rw [e]; exact ⟨(G.wires _ (hl _ hp) a ha).2.2.1, (G.mask_op (hl _ hp) ha).1⟩) (by
    rw [moved, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, (F.places_sorted (by omega) hd).imp_of_mem fun {p q} hp hq lt => ?_⟩
    · rw [kept_moves (F.steps p (hl p hp)), List.map_map, List.map_map]
      simpa [List.map_map, Function.comp_def] using (G.nodup p (hl p hp)).map (f := (·.val)) fun _ _ => UScalar.eq_of_val_eq
    · simp only [onFun, kept_moves (F.steps p (hl p hp)), kept_moves (F.steps q (hl q hq)), List.map_map, List.disjoint_left, List.mem_map]
      rintro _ ⟨a, ha, rfl⟩ ⟨c, hc, e⟩
      exact lt.ne (G.once p (hl p hp) q (hl q hq) a ha c hc e.symm))
  rw [← shown_points F.toFramed b hl] at i1 i2 i3
  have st (n) : Stays P n m (shown' P E (places P (d + 1)) m) := by
    refine ⟨fun u => shown_keeps F S fun p hp => mem.1 hp, fun w _ U q => (shown_values w).resolve_right fun ⟨_, p, hp, a, ha, e⟩ => ?_,
      fun w _ q _ => i2 w fun b hb => ?_⟩
    · rcases mask_kind (F.steps p (hl p hp)) ha with ⟨_, _, t⟩ | ⟨_, t⟩ <;> simp [e, q] at t
    · obtain ⟨hp, a, ha, e⟩ := inl.1 hb
      rw [e]
      exact ⟨fun t => by simpa [show a.2.val = w from t, q] using (G.wires _ (hl _ hp) a ha).2.2.1, fun t : a.1.val = w => (G.mask_op (hl _ hp) ha).2 (t ▸ q)⟩
  refine ⟨S.next (st P.nodes.val.length).keeps le_rfl (by omega) (fun w hw _ t => ?_) (fun w _ _ t => .inl ((shown_values w).resolve_right fun q => t q.1))
    fun p hp u hu t => or_iff_not_imp_right.2 fun c => ?_, st⟩
  · cases q : ((moved P (places P (d + 1))).filter (·.2.1 = w)).getLast? with
    | none =>
      exact .inl ⟨hw, (i1 w fun b hb e => by simpa [e] using List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 q) b hb).resolve_left t⟩
    | some z =>
      obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getLast? q)
      obtain ⟨hp, a, ha, e⟩ := inl.1 m1
      have ew : a.2.val = w := by simpa [e] using m2
      have k : keptAs P w = some (z.1, z.2.2) := by
        rw [keptAs, List.filter_flatMap, ← flat_filter (R := fun p => (step P p).round.val = d + 1) fun p hp c => ?_, ← List.filter_flatMap,
          ← F.rounds _ (by omega) hd]
        · exact congrArg (Option.map _) q
        refine List.filter_eq_nil_iff.2 fun x hx t => ?_
        obtain ⟨x1, a', ha', e'⟩ := (mem_moved (l := [p]) F.toFramed (by simpa using hp)).1 (by simpa [moved] using hx)
        have r1 := (G.wires _ (hl _ ‹_›) a ha).2.2.2.1
        have r2 := (G.wires _ (List.mem_singleton.1 x1 ▸ List.mem_range.1 hp) a' ha').2.2.2.1
        have : a'.2.val = w := by simpa [e'] using t
        rw [ew] at r1
        rw [this, r1, List.mem_singleton.1 x1] at r2
        simp [← r2, (mem.1 ‹z.1 ∈ _›).2] at c
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (has_public F (hl _ hp))
      have r := shown_reply (E := E) (m := m) F hl hp hu
      have lt : z.2.2 < w := ((firmMirrored_holds P F).kept w _ k).1
      rw [i3 w z q] at t ⊢
      have ng : (node P z.2.2).op ≠ .Given := e ▸ (G.mask_op (hl _ hp) ha).2
      exact .inr (r ▸ .kept k lt hu (F.fresh _ (hl _ hp) u hu).1 (r ▸ hE _ hp) (add_left t)
        ((S.points _ (lt.trans hw) ng (add_left t)).mono (st P.nodes.val.length).keeps le_rfl (lt.trans hw)))
  · refine shown_other (E := E) (m := m) (fun q hq a ha e => c ?_) ▸ t
    rw [(F.fresh q (hl q hq) a ha).2 p hp (UScalar.eq_of_val_eq e ▸ hu), (mem.1 hq).2]
/-- The places up to the first malformed one. -/
theorem after_eq {x : Member} (F : FirmOk x.plan) (hd : x.done < rounds x.plan) (reply : Bytes) : ∃ E l,
    x.afterPlaces reply = shown' x.plan E l x.mem ∧ (∀ p ∈ l, p ∈ places x.plan (x.done + 1)) ∧
    ((¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) → l = places x.plan (x.done + 1) ∧ ∀ p ∈ l, (E p).There) := by
  have nd : (places x.plan (x.done + 1)).Nodup := (F.places_sorted (by omega) hd).imp Nat.ne_of_lt
  have mem {p : ℕ} := F.mem_places (r := x.done + 1) (by omega) hd (p := p)
  have eq (i) : ∃ b, x.openedAt reply i = Party.opened (step x.plan (places x.plan (x.done + 1))[i]!) x.me b := ⟨_, rfl⟩
  unfold Member.afterPlaces
  generalize places x.plan (x.done + 1) = L at *
  have idx {i} (hi : i < L.length) : L.idxOf L[i]! = i := by rw [bang hi, nd.idxOf_getElem]
  have sub {i} (hi : i ∈ (List.range L.length).takeWhile fun i => (x.openedAt reply i).isSome) : i < L.length :=
    List.mem_range.1 ((List.takeWhile_sublist _).subset hi)
  refine ⟨fun p => ((x.openedAt reply (L.idxOf p)).getD default).1, ((List.range L.length).takeWhile fun i => (x.openedAt reply i).isSome).map (L[·]!),
    ?_, List.forall_mem_map.2 fun i hi => bang_mem (sub hi), fun ok => ⟨?_, List.forall_mem_map.2 fun i hi => ?_⟩⟩
  · rw [shown', List.foldl_map]
    exact List.foldl_ext _ _ _ fun m i hi => by rw [idx (sub hi)]
  · rw [List.takeWhile_eq_self_iff.2 fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, List.mem_range.1 hi, c⟩]
    exact List.ext_getElem (by simp) fun i a c => by simp [List.getElem?_eq_getElem c]
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 fun c => ok ⟨i, sub hi, c⟩
    have at' := (mem.1 (bang_mem (sub hi))).1
    simp only [idx (sub hi), he]
    exact ((Batch.Proof.Safe.opened_facts (F.steps _ at') ((eq i).choose_spec ▸ he)).1 (has_public F at')).there

end Refine.SeedEngineFirm.Honest.Parts
