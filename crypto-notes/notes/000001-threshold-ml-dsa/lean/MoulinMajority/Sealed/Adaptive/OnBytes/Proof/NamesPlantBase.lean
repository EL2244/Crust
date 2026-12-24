import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NamesBase
/-! # Names may be drawn ahead and used in order: the table and the list of names

A run key is a name once its pair is listed, and seeds are names once they are bound. Before this no call reads them, unless a party has
fallen, and then they never become names. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ}

instance (x : Ser G) : Nonempty x.Ans := by
  have c (c : Cell G) : Nonempty c.Ans := ⟨c.law.support_nonempty.some⟩
  have p (c : Point G) : Nonempty c.Ans := ⟨c.law.support_nonempty.some⟩
  have o (z : Ora) : Nonempty z.Ans := ⟨(Ora.law z).support_nonempty.some⟩
  rcases x with x | _ | _ | _ | _ | _
  · cases x <;> first | exact c _ | exact p _ | exact ⟨0⟩
  exacts [⟨0⟩, ⟨true⟩, ⟨true⟩, o _, o _]

/-! ## Names that the table has fixed -/
def IsName (l : Listing G) (sown : List (Sown G)) : Cell G ⊕ Ora → Prop
  | .inl (.key rid p) => Within l rid p | .inl (.seeds i s th) => ∃ x ∈ sown, (x.i, x.s, x.th) = (i, s, th) | _ => False
/-- The cell holds no name, now or later. -/
def Spare (u : Shelf G) (sown : List (Sown G)) : Cell G ⊕ Ora → Prop
  | .inl (.key rid p) => ¬ Within u.listed rid p ∧ Opened u.fallen p
  | .inl (.seeds i s th) => (∀ x ∈ sown, (x.i, x.s, x.th) ≠ (i, s, th)) ∧ i ∈ u.fallen
  | _ => True
def fixedAt (T : Tab (Below G)) (l : Listing G) (rids : List Dig) (sown : List (Sown G)) : Handle G M → Option Dig
  | .inl h => rids[h.1.1]?.bind fun rid => if Within l rid h.2 then T (.inl (.key rid h.2)) else none
  | .inr h => sown[h.1.1]?.bind fun x => if x.i = h.2.1 then (T (.inl (.seeds x.i x.s x.th))).map (· h.2.2) else none
def merged (T : Tab (Below G)) (l : Listing G) (rids : List Dig) (sown : List (Sown G)) (f : Names G M) : Names G M :=
  fun h => (fixedAt T l rids sown h).getD (f h)
structure Tied (u : Shelf G) (rids : List Dig) (sown : List (Sown G)) (S : Finset Dig) (S' : Finset (Sown G)) (T T' : Tab (Below G)) : Prop where
  (rnd : rids.Nodup) (rsub : ∀ y ∈ rids, y ∈ S) (snd : sown.Nodup) (ssub : ∀ y ∈ sown, y ∈ S')
  listed : ∀ rid p, Within u.listed rid p → rid ∈ rids
  keys : ∀ rid p, ¬ Within u.listed rid p → ¬ Opened u.fallen p → T (.inl (.key rid p)) = none
  seeds : ∀ i s th, (∀ x ∈ sown, (x.i, x.s, x.th) ≠ (i, s, th)) → i ∉ u.fallen → T (.inl (.seeds i s th)) = none
  mem : ∀ z ∈ u.sown, z.1 ∈ sown
  mem' : ∀ x ∈ sown, ∃ y, (x, y) ∈ u.sown ∧ T (.inl (.seeds x.i x.s x.th)) = some y
  same : ∀ z, ¬ IsName u.listed sown z → T z = T' z
  (streams : u.streams = []) (dithers : u.dithers = [])
variable {u : Shelf G} {rids : List Dig} {sown : List (Sown G)} {S : Finset Dig} {S' : Finset (Sown G)} {T T' : Tab (Below G)}
theorem Tied.mono (h : Tied u rids sown S S' T T') {S₁ S₁'} (a : S ⊆ S₁) (b : S' ⊆ S₁') : Tied u rids sown S₁ S₁' T T' :=
  { h with rsub := fun y m => a (h.rsub y m), ssub := fun y m => b (h.ssub y m) }
theorem Spare.no {z : Cell G ⊕ Ora} (n : Spare u sown z) : ¬ IsName u.listed sown z := by
  rcases z with c | _
  · cases c <;> first | exact n.1 | exact fun ⟨x, m, e⟩ => n.1 x m e | exact id
  · exact id
theorem off_name {z : Cell G ⊕ Ora} (n : Spare u sown z) (y) {c : Cell G ⊕ Ora} (m : IsName u.listed sown c) : put T z y c = T c :=
  put_ne _ _ fun e => n.no (by subst e; exact m)
theorem Tied.put (h : Tied u rids sown S S' T T') {z} (n : Spare u sown z) (y) :
    Tied u rids sown S S' (put T z y) (put T' z y) := { h with
  keys := fun rid p a b => (put_ne _ _ fun e => b (by subst e; exact n.2)).trans (h.keys rid p a b)
  seeds := fun i s th a b => (put_ne _ _ fun e => b (by subst e; exact n.2)).trans (h.seeds i s th a b)
  mem' := fun x m => (h.mem' x m).imp fun _ e => ⟨e.1, (off_name n y (c := .inl (.seeds x.i x.s x.th)) ⟨x, m, rfl⟩).trans e.2⟩
  same := fun c m => by
    by_cases e : c = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne _ _ e, put_ne _ _ e, h.same c m] }
theorem merged_put {z : Cell G ⊕ Ora} (n : Spare u sown z) (y) : merged (M := M) (put T z y) u.listed rids sown = merged T u.listed rids sown := by
  funext f h
  simp only [merged]
  congr 1
  rcases h with h | h <;> simp only [fixedAt]
  · refine congrArg _ (funext fun rid => ?_)
    split
    · next w => exact off_name n y (c := .inl (.key rid h.2)) w
    · rfl
  · cases e : sown[h.1.1]? with
    | none => rfl
    | some x => rw [Option.bind_some, Option.bind_some, off_name n y (c := .inl (.seeds x.i x.s x.th)) ⟨x, List.mem_of_getElem? e, rfl⟩]
/-- A value of the list has a number. -/
theorem numbers {β : Type} {l : List β} {S : Finset β} {x : β} (nd : l.Nodup) (sub : ∀ y ∈ l, y ∈ S) (few : #S ≤ M) (m : x ∈ l) :
    ∃ k, num M l x = some k ∧ l[k.1]? = some x := by
  obtain ⟨-, -, e, k⟩ := entered (M := M) (x := x) nd sub (by rwa [ins, insert_eq_of_mem (sub x m)])
  rwa [(e.resolve_right fun e => e.1 m).2] at k
/-- An identifier is listed and gets a number. -/
theorem Tied.list (h : Tied u rids sown S S' T T') (rid : Dig) (A : Finset (Party G)) (few : #(ins rid S) ≤ M) :
    Tied { u with listed := listing u.listed u.fallen rid A } (enter M rids rid) sown (ins rid S) S' T T' ∧
      merged (M := M) T (listing u.listed u.fallen rid A) (enter M rids rid) sown = merged T u.listed rids sown := by
  obtain ⟨nd, sub, e, k, -, ek⟩ := entered h.rnd h.rsub few
  refine ⟨{ h with
    rnd := nd
    rsub := sub
    listed := fun r p w => (within_listing w).elim (fun w => ?_) fun w => w.1.symm ▸ List.mem_of_getElem? ek
    keys := fun r p a => h.keys r p fun w => a w.listing
    same := fun z n => h.same z fun m => n ?_ }, ?_⟩
  · rcases e with e | e
    · rw [e.2]; exact h.listed r p w
    · rw [e.2.1]; exact List.mem_append_left _ (h.listed r p w)
  · rcases z with c | _
    · cases c <;> first | exact Within.listing m | exact m
    · exact m
  funext f x
  rcases x with ⟨j, p⟩ | x
  swap; · rfl
  have old (r) : (if Within (listing u.listed u.fallen rid A) r p then T (.inl (.key r p)) else none) =
      if Within u.listed r p then T (.inl (.key r p)) else none := by
    by_cases w : Within u.listed r p
    · rw [if_pos w, if_pos w.listing]
    · rw [if_neg w]; split
      · next v => exact h.keys r p w ((within_listing v).resolve_left w).2
      · rfl
  simp only [merged, fixedAt, old]
  rcases e with e | e
  · rw [e.2]
  rw [e.2.1]
  rcases lt_trichotomy j.1 rids.length with c | c | c
  · rw [List.getElem?_append_left c]
  · rw [c, List.getElem?_concat_length, List.getElem?_eq_none le_rfl, Option.bind_some, if_neg fun w => e.1 (h.listed rid p w)]; rfl
  · rw [List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none c.le]
theorem Tied.fall (h : Tied u rids sown S S' T T') (j : Party G) : Tied { u with fallen := u.fallen ++ [j] } rids sown S S' T T' := { h with
  keys := fun r p a b => h.keys r p a fun o => b (o.imp (List.mem_append_left _) (List.mem_append_left _))
  seeds := fun i s th a b => h.seeds i s th a fun o => b (List.mem_append_left _ o) }
variable {late : Bool} {fin : Bool → Shelf G → ℝ≥0∞} {x : Ser G} {k : x.Ans → Prog (Ser G) Ser.Ans Bool} {F : Names G M → ℝ≥0∞}
/-- The read of a listed run key fixes one name. -/
theorem key_fixed (h : Tied u rids sown S S' T T') {rid : Dig} {j : Fin M} (e : rids[j.1]? = some rid) {p : Party G × Party G} (s : Within u.listed rid p)
    (q : Dig → Low G (x.Ans × Shelf G)) (step : ∀ n T₁, Tied u rids sown S S' T₁ T' → (∀ f, merged T₁ u.listed rids sown f (.inl (j, p)) = n) →
      after (belowLaw G) (ser late) fin k (q n) T₁ = avg (unif (Names G M)) fun f => F (merged T₁ u.listed rids sown f)) :
    after (belowLaw G) (ser late) fin k (.ask (.inl (.key rid p)) q) T = avg (unif (Names G M)) fun f => F (merged T u.listed rids sown f) := by
  rw [after_ask, Key.cell]
  cases c : T (.inl (.key rid p)) with
  | some n => exact step n T h fun f => by simp only [merged, fixedAt, e, Option.bind_some, if_pos s, c, Option.getD_some]
  | none =>
    rw [MoulinMajority.Sessions.avg_unif_set (X := Names G M) (Y := Dig) (· (.inl (j, p))) (update · (.inl (j, p))) (fun _ _ => update_self ..)
      (fun _ _ => by simp), Key.avg_comm]
    refine congrArg (avg (unif Dig)) (funext fun n => (step n (put T (.inl (.key rid p)) n) { h with
      keys := fun r p' a b => (put_ne _ _ (fun w => a (by cases w; exact s))).trans (h.keys r p' a b)
      seeds := fun i s th a b => (put_ne _ _ (by nofun)).trans (h.seeds i s th a b)
      mem' := fun x m => (h.mem' x m).imp fun _ w => ⟨w.1, (put_ne _ _ (by nofun)).trans w.2⟩
      same := fun z m => (put_ne _ _ (fun w => m (by subst w; exact s))).trans (h.same z m) } fun f => ?_).trans ?_)
    · simp only [merged, fixedAt, e, Option.bind_some, if_pos s, put_self, Option.getD_some]
    refine congrArg _ (funext fun f => congrArg F (funext fun a => ?_))
    by_cases w : a = .inl (j, p)
    · subst w; simp only [merged, fixedAt, e, Option.bind_some, if_pos s, update_self, put_self, Option.getD_some, c, Option.getD_none]
    simp only [merged, update_of_ne w]
    congr 1
    rcases a with ⟨j', p'⟩ | a
    · simp only [fixedAt]
      cases e' : rids[j'.1]? with
      | none => rfl
      | some r =>
        rw [Option.bind_some, Option.bind_some, put_ne _ _ fun v => w ?_]
        cases v
        rw [get_inj h.rnd e' e]
    · simp only [fixedAt, fun x : Sown G => put_ne T n (show (Sum.inl (.seeds x.i x.s x.th) : Cell G ⊕ Ora) ≠ .inl (.key rid p) by nofun)]
/-- The read of the seeds of a draw fixes 64 names. -/
theorem seeds_fixed (h : Tied u rids sown S S' T T') {y : Sown G} (free : u.Free y ∧ y.i ∉ u.fallen) (few : #(ins y S') ≤ M)
    (q : (Fin 64 → Dig) → Low G (x.Ans × Shelf G)) : ∃ j, num M (enter M sown y) y = some j ∧
    ((∀ v T₁, Tied { u with sown := u.sown ++ [(y, v)] } rids (enter M sown y) S (ins y S') T₁ T' →
      (∀ f c, merged T₁ u.listed rids (enter M sown y) f (.inr (j, y.i, c)) = v c) →
      after (belowLaw G) (ser late) fin k (q v) T₁ = avg (unif (Names G M)) fun f => F (merged T₁ u.listed rids (enter M sown y) f)) →
    after (belowLaw G) (ser late) fin k (.ask (.inl (.seeds y.i y.s y.th)) q) T = avg (unif (Names G M)) fun f => F (merged T u.listed rids sown f)) := by
  obtain ⟨nd, sub, e, j, ej, ej'⟩ := entered h.snd h.ssub few
  refine ⟨j, ej, fun step => ?_⟩
  rw [after_ask, Key.cell]
  rcases e with ⟨m, e⟩ | ⟨m, e, lt⟩ <;> rw [e] at step nd sub ej'
  · obtain ⟨v, -, c⟩ := h.mem' y m
    rw [c]
    exact step v T { h with
      ssub := sub
      mem := fun z w => (List.mem_append.1 w).elim (h.mem z) fun w => by rw [List.mem_singleton.1 w]; exact m
      mem' := fun x w => (h.mem' x w).imp fun _ w => ⟨List.mem_append_left _ w.1, w.2⟩ }
      fun f c' => by simp only [merged, fixedAt, ej', Option.bind_some, c, if_true, Option.map_some, Option.getD_some]
  have apart (x) (w : x ∈ sown) : (x.i, x.s, x.th) ≠ (y.i, y.s, y.th) := fun v =>
    let ⟨_, w', _⟩ := h.mem' x w; m (free.1 _ w' v ▸ w)
  have apart' (x) (w : x ∈ sown) : (Sum.inl (.seeds x.i x.s x.th) : Cell G ⊕ Ora) ≠ .inl (.seeds y.i y.s y.th) := fun v =>
    apart x w (by simpa using v)
  have ej : j.1 = sown.length := by
    obtain ⟨l, v⟩ := List.getElem?_eq_some_iff.1 ej'
    refine le_antisymm (by simpa [Nat.lt_succ_iff] using l) (not_lt.1 fun c => m ?_)
    rw [List.getElem_append_left c] at v; exact v ▸ List.getElem_mem _
  rw [h.seeds _ _ _ apart free.2, MoulinMajority.Sessions.avg_unif_set (X := Names G M) (Y := Fin 64 → Dig) (fun f c => f (.inr (j, y.i, c)))
    (fun f v a => match a with | .inr (j', i, c) => if (j', i) = (j, y.i) then v c else f a | _ => f a) (fun _ _ => by simp)
    (fun f v => funext fun a => by
      rcases a with a | ⟨j', i, c⟩
      · rfl
      · by_cases w : (j', i) = (j, y.i)
        · cases w; simp
        · simp only [if_neg w]), Key.avg_comm]
  refine congrArg (avg (unif (Fin 64 → Dig))) (funext fun v => (step v (put T (.inl (.seeds y.i y.s y.th)) v) { h with
    snd := nd
    ssub := sub
    keys := fun r p a b => (put_ne _ _ (by nofun)).trans (h.keys r p a b)
    seeds := fun i s th w b => (put_ne _ _ (fun c => w y (by simp) (by simpa using c.symm))).trans
      (h.seeds i s th (fun x m => w x (List.mem_append_left _ m)) b)
    mem := fun z w => (List.mem_append.1 w).elim (fun w => List.mem_append_left _ (h.mem z w)) fun w => by rw [List.mem_singleton.1 w]; simp
    mem' := fun x w => (List.mem_append.1 w).elim
      (fun w => (h.mem' x w).imp fun _ c => ⟨List.mem_append_left _ c.1, (put_ne _ _ (apart' x w)).trans c.2⟩)
      fun w => by rw [List.mem_singleton.1 w]; exact ⟨v, by simp, put_self ..⟩
    same := fun z m => (put_ne _ _ (fun w => m (by subst w; exact ⟨y, by simp, rfl⟩))).trans (h.same z fun w => m ?_) } fun f c => ?_).trans ?_)
  · rcases z with c | _
    · cases c <;> first | exact w.imp fun _ w => ⟨List.mem_append_left _ w.1, w.2⟩ | exact w
    · exact w
  · simp only [merged, fixedAt, ej', Option.bind_some, put_self, if_true, Option.map_some, Option.getD_some]
  refine congrArg _ (funext fun f => congrArg F (funext fun a => ?_))
  rcases a with a | ⟨j', i, c⟩
  · simp only [merged, fixedAt, fun r => put_ne T v (show (Sum.inl (.key r a.2) : Cell G ⊕ Ora) ≠ .inl (.seeds y.i y.s y.th) by nofun)]
  simp only [merged, fixedAt]
  rcases lt_trichotomy j'.1 sown.length with w | w | w
  · have ne : (j', i) ≠ (j, y.i) := fun c => by cases c; omega
    rw [List.getElem?_append_left w, List.getElem?_eq_getElem w, Option.bind_some, Option.bind_some,
      put_ne _ _ (apart' _ (List.getElem_mem _)), if_neg ne]
  · obtain rfl : j' = j := Fin.ext (w.trans ej.symm)
    rw [ej', List.getElem?_eq_none w.ge, Option.bind_some, put_self]
    by_cases c : y.i = i
    · subst c; simp
    · simp [c, Ne.symm c]
  · have ne : (j', i) ≠ (j, y.i) := fun c => by cases c; omega
    rw [List.getElem?_eq_none (by simpa using w), List.getElem?_eq_none w.le, if_neg ne]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Naming
