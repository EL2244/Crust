import MoulinHelped.Sealed.OnBytes.Proof.NamesBase
import MoulinHelped.Sealed.Proof.Inner.Fill
/-! # Names may be drawn ahead and used in order: the table and the list of names -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Linking.Guess (put put_self put_ne)
variable {G : Setup} {M : ℕ} {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Tools -/
/-- The mean at the end, where q answers the present call and k goes on. -/
def after (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → ℝ≥0∞) {x : Q} (k : R x → Prog Q R α)
    (q : Prog Z V (R x × σ)) (T : Tab V) : ℝ≥0∞ := avg (lazy μ (q.bind fun r => (k r.1).serve h r.2) T) fun r => fin r.1 r.2
theorem after_ask {μ : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {fin : α → σ → ℝ≥0∞} {x : Q} {k : R x → Prog Q R α}
    (c : Z) (g : V c → Prog Z V (R x × σ)) (T : Tab V) :
    after μ h fin k (.ask c g) T = Key.cell μ c T fun y T => after μ h fin k (g y) T := by
  unfold after Key.cell
  cases hc : T c with
  | some v => exact congrArg (avg · _) (lazy_ask_some _ hc)
  | none => exact (congrArg (avg · _) (lazy_ask_none _ hc)).trans (Key.avg_bind' _ _ _)
theorem cell_same {μ : (z : Z) → PMF (V z)} {c : Z} {T T' : Tab V} (e : T c = T' c) {F F' : V c → Tab V → ℝ≥0∞}
    (h : ∀ y, F y (put T c y) = F' y (put T' c y)) : Key.cell μ c T F = Key.cell μ c T' F' := by
  unfold Key.cell; rw [← e]
  cases u : T c with
  | none => exact congrArg (avg (μ c)) (funext h)
  | some v =>
    have := h v
    rwa [Sessions.put_same u, Sessions.put_same (e ▸ u)] at this
theorem _root_.MoulinHelped.Sealed.OnBytes.Few.le [∀ x, Nonempty (R x)] {f : Q → Option β} {n : ℕ} (p : Prog Q R α) : ∀ S, Few f p S n → #S ≤ n := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun S h => let ⟨b, m⟩ := q.support_nonempty; ih b S (h b m)
  | ask x k ih =>
    intro S h
    refine le_trans (card_le_card ?_) (ih _ _ (h (Classical.arbitrary _)))
    cases f x
    exacts [Finset.Subset.refl _, subset_insert _ _]
instance (x : Ser G) : Nonempty x.Ans := by
  have c (c : Cell G) : Nonempty c.Ans := ⟨c.law.support_nonempty.some⟩
  have p (c : Point G) : Nonempty c.Ans := ⟨c.law.support_nonempty.some⟩
  have o (z : Ora) : Nonempty z.Ans := ⟨(Ora.law z).support_nonempty.some⟩
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _
  exacts [c _, p _, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨()⟩, ⟨()⟩, ⟨0⟩, ⟨true⟩, o _, o _, ⟨0⟩]
/-- A value joins a set. -/
def ins (x : β) (S : Finset β) : Finset β := insert x S
theorem sub_ins (x : β) (S : Finset β) : S ⊆ ins x S := subset_insert _ _
theorem entered {l : List β} {S : Finset β} {x : β} (nd : l.Nodup) (sub : ∀ y ∈ l, y ∈ S) (few : #(ins x S) ≤ M) :
    (enter M l x).Nodup ∧ (∀ y ∈ enter M l x, y ∈ ins x S) ∧ (x ∈ l ∧ enter M l x = l ∨ x ∉ l ∧ enter M l x = l ++ [x] ∧ l.length < M) ∧
      ∃ k, num M (enter M l x) x = some k ∧ (enter M l x)[k.1]? = some x := by
  unfold ins at few ⊢
  have len {l : List β} (nd : l.Nodup) (sub : ∀ y ∈ l, y ∈ insert x S) : l.length ≤ M :=
    (List.toFinset_card_of_nodup nd).ge.trans ((card_le_card fun y m => sub y (List.mem_toFinset.1 m)).trans few)
  have last {l : List β} (nd : l.Nodup) (sub : ∀ y ∈ l, y ∈ insert x S) (m : x ∈ l) : ∃ k, num M l x = some k ∧ l[k.1]? = some x := by
    have lt := List.idxOf_lt_length_of_mem m
    exact ⟨⟨_, lt.trans_le (len nd sub)⟩, dif_pos ⟨m, lt.trans_le (len nd sub)⟩, by simp [List.getElem?_eq_getElem lt]⟩
  by_cases m : x ∈ l
  · have e : enter M l x = l := if_pos (.inl m)
    have s (y) (u : y ∈ l) := mem_insert_of_mem (b := x) (sub y u)
    rw [e]; exact ⟨nd, s, .inl ⟨m, rfl⟩, last nd s m⟩
  · have nd' : (l ++ [x]).Nodup := by simpa [List.nodup_append] using ⟨nd, fun a u c => m (c ▸ u)⟩
    have s (y) (u : y ∈ l ++ [x]) : y ∈ insert x S := (List.mem_append.1 u).elim (fun u => mem_insert_of_mem (sub y u))
      fun u => List.mem_singleton.1 u ▸ mem_insert_self ..
    have lt : l.length < M := by simpa [Nat.succ_le_iff] using len nd' s
    have e : enter M l x = l ++ [x] := if_neg (not_or.2 ⟨m, lt.not_ge⟩)
    rw [e]; exact ⟨nd', s, .inr ⟨m, rfl, lt⟩, last nd' s (by simp)⟩

/-! ## Names that the table has fixed -/
def IsName : Cell G ⊕ Ora → Prop | .inl (.key ..) | .inl (.seeds ..) => True | _ => False
def fixedAt (T : Tab (Below G)) (rids : List Dig) (sown : List (Sown G)) : Handle G M → Option Dig
  | .inl h => rids[h.1.1]?.bind fun rid => T (.inl (.key rid h.2))
  | .inr h => sown[h.1.1]?.bind fun x => if x.i = h.2.1 then (T (.inl (.seeds x.i x.s x.th))).map (· h.2.2) else none
def merged (T : Tab (Below G)) (rids : List Dig) (sown : List (Sown G)) (f : Names G M) : Names G M :=
  fun h => (fixedAt T rids sown h).getD (f h)
structure Tied (u : Shelf G) (rids : List Dig) (sown : List (Sown G)) (S : Finset Dig) (S' : Finset (Sown G)) (T T' : Tab (Below G)) : Prop where
  (rnd : rids.Nodup) (rsub : ∀ y ∈ rids, y ∈ S) (snd : sown.Nodup) (ssub : ∀ y ∈ sown, y ∈ S')
  keys : ∀ rid ∉ rids, ∀ p, T (.inl (.key rid p)) = none
  seeds : ∀ i s th, (∀ x ∈ sown, (x.i, x.s, x.th) ≠ (i, s, th)) → T (.inl (.seeds i s th)) = none
  mem : ∀ z ∈ u.sown, z.1 ∈ sown
  mem' : ∀ x ∈ sown, ∃ y, (x, y) ∈ u.sown ∧ T (.inl (.seeds x.i x.s x.th)) = some y
  same : ∀ z, ¬ IsName z → T z = T' z
  (streams : u.streams = []) (dithers : u.dithers = [])
variable {u : Shelf G} {rids : List Dig} {sown : List (Sown G)} {S : Finset Dig} {S' : Finset (Sown G)} {T T' : Tab (Below G)}
theorem Tied.mono (h : Tied u rids sown S S' T T') {S₁ S₁'} (a : S ⊆ S₁) (b : S' ⊆ S₁') : Tied u rids sown S₁ S₁' T T' :=
  { h with rsub := fun y m => a (h.rsub y m), ssub := fun y m => b (h.ssub y m) }
theorem off_name {z : Cell G ⊕ Ora} (n : ¬ IsName z) (y) {c : Cell G ⊕ Ora} (m : IsName c) : put T z y c = T c :=
  put_ne _ _ fun e => n (by subst e; exact m)
theorem Tied.put (h : Tied u rids sown S S' T T') {z} (n : ¬ IsName z) (y) :
    Tied u rids sown S S' (put T z y) (put T' z y) := { h with
  keys := fun rid m p => (off_name n y (by trivial)).trans (h.keys rid m p)
  seeds := fun i s th m => (off_name n y (by trivial)).trans (h.seeds i s th m)
  mem' := fun x m => (h.mem' x m).imp fun _ e => ⟨e.1, (off_name n y (by trivial)).trans e.2⟩
  same := fun c m => by
    by_cases e : c = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne _ _ e, put_ne _ _ e, h.same c m] }
theorem merged_put {z : Cell G ⊕ Ora} (n : ¬ IsName z) (y) : merged (M := M) (put T z y) rids sown = merged T rids sown := by
  funext f h
  rcases h with h | h
  · simp only [merged, fixedAt, fun rid => off_name (T := T) n y (c := .inl (.key rid h.2)) trivial]
  · simp only [merged, fixedAt, fun x : Sown G => off_name (T := T) n y (c := .inl (.seeds x.i x.s x.th)) trivial]
/-- A new identifier gets a number. -/
theorem Tied.enter (h : Tied u rids sown S S' T T') (rid : Dig) (few : #(ins rid S) ≤ M) :
    Tied u (enter M rids rid) sown (ins rid S) S' T T' ∧ merged (M := M) T (enter M rids rid) sown = merged T rids sown ∧
      ∃ k, num M (enter M rids rid) rid = some k ∧ (enter M rids rid)[k.1]? = some rid := by
  obtain ⟨nd, sub, e, k⟩ := entered h.rnd h.rsub few
  refine ⟨{ h with rnd := nd, rsub := sub, keys := fun r m => h.keys r fun c => m ?_ }, ?_, k⟩
  · rcases e with e | e
    · rwa [e.2]
    · rw [e.2.1]; exact List.mem_append_left _ c
  rcases e with e | e
  · rw [e.2]
  rw [e.2.1]
  funext f x
  rcases x with ⟨j, p⟩ | x
  swap; · rfl
  simp only [merged, fixedAt]
  rcases lt_trichotomy j.1 rids.length with c | c | c
  · rw [List.getElem?_append_left c]
  · rw [c, List.getElem?_concat_length, List.getElem?_eq_none le_rfl, Option.bind_some, h.keys rid e.1]; rfl
  · rw [List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none c.le]
variable {late : Bool} {fin : Bool → Shelf G → ℝ≥0∞} {x : Ser G} {k : x.Ans → Prog (Ser G) Ser.Ans Bool} {F : Names G M → ℝ≥0∞}
/-- The read of a run key fixes one name. -/
theorem key_fixed (h : Tied u rids sown S S' T T') {rid : Dig} {j : Fin M} (e : rids[j.1]? = some rid) (p : Party G × Party G)
    (q : Dig → Low G (x.Ans × Shelf G)) (step : ∀ n T₁, Tied u rids sown S S' T₁ T' → (∀ f, merged T₁ rids sown f (.inl (j, p)) = n) →
      after (belowLaw G) (ser late) fin k (q n) T₁ = avg (unif (Names G M)) fun f => F (merged T₁ rids sown f)) :
    after (belowLaw G) (ser late) fin k (.ask (.inl (.key rid p)) q) T = avg (unif (Names G M)) fun f => F (merged T rids sown f) := by
  rw [after_ask, Key.cell]
  cases c : T (.inl (.key rid p)) with
  | some n => exact step n T h fun f => by simp only [merged, fixedAt, e, Option.bind_some, c, Option.getD_some]
  | none =>
    have mem : rid ∈ rids := List.mem_of_getElem? e
    rw [Sessions.avg_unif_set (X := Names G M) (Y := Dig) (· (.inl (j, p))) (update · (.inl (j, p))) (fun _ _ => update_self ..)
      (fun _ _ => by simp), Key.avg_comm]
    refine congrArg (avg (unif Dig)) (funext fun n => (step n (put T (.inl (.key rid p)) n) { h with
      keys := fun r m p' => (put_ne _ _ (fun w => m (by cases w; exact mem))).trans (h.keys r m p')
      seeds := fun i s th m => (put_ne _ _ (by nofun)).trans (h.seeds i s th m)
      mem' := fun x m => (h.mem' x m).imp fun _ w => ⟨w.1, (put_ne _ _ (by nofun)).trans w.2⟩
      same := fun z m => (put_ne _ _ (fun w => m (by subst w; trivial))).trans (h.same z m) } fun f => ?_).trans ?_)
    · simp only [merged, fixedAt, e, Option.bind_some, put_self, Option.getD_some]
    refine congrArg _ (funext fun f => congrArg F (funext fun a => ?_))
    by_cases w : a = .inl (j, p)
    · subst w; simp only [merged, fixedAt, e, Option.bind_some, update_self, put_self, Option.getD_some, c, Option.getD_none]
    simp only [merged, update_of_ne w]
    congr 1
    rcases a with ⟨j', p'⟩ | a
    · simp only [fixedAt]
      cases e' : rids[j'.1]? with
      | none => rfl
      | some r =>
        refine put_ne _ _ fun v => w ?_
        cases v
        obtain ⟨l, v⟩ := List.getElem?_eq_some_iff.1 e; obtain ⟨l', v'⟩ := List.getElem?_eq_some_iff.1 e'
        rw [Fin.ext ((List.Nodup.getElem_inj_iff h.rnd).1 (v'.trans v.symm))]
    · simp only [fixedAt, fun x : Sown G => put_ne T n (show (Sum.inl (.seeds x.i x.s x.th) : Cell G ⊕ Ora) ≠ .inl (.key rid p) by nofun)]
/-- The read of the seeds of a draw fixes 64 names. -/
theorem seeds_fixed (h : Tied u rids sown S S' T T') {y : Sown G} (free : u.Free y) (few : #(ins y S') ≤ M)
    (q : (Fin 64 → Dig) → Low G (x.Ans × Shelf G)) : ∃ j, num M (enter M sown y) y = some j ∧
    ((∀ v T₁, Tied { u with sown := u.sown ++ [(y, v)] } rids (enter M sown y) S (ins y S') T₁ T' →
      (∀ f c, merged T₁ rids (enter M sown y) f (.inr (j, y.i, c)) = v c) →
      after (belowLaw G) (ser late) fin k (q v) T₁ = avg (unif (Names G M)) fun f => F (merged T₁ rids (enter M sown y) f)) →
    after (belowLaw G) (ser late) fin k (.ask (.inl (.seeds y.i y.s y.th)) q) T = avg (unif (Names G M)) fun f => F (merged T rids sown f)) := by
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
    let ⟨_, w', _⟩ := h.mem' x w; m (free _ w' v ▸ w)
  have apart' (x) (w : x ∈ sown) : (Sum.inl (.seeds x.i x.s x.th) : Cell G ⊕ Ora) ≠ .inl (.seeds y.i y.s y.th) := fun v =>
    apart x w (by simpa using v)
  have ej : j.1 = sown.length := by
    obtain ⟨l, v⟩ := List.getElem?_eq_some_iff.1 ej'
    refine le_antisymm (by simpa [Nat.lt_succ_iff] using l) (not_lt.1 fun c => m ?_)
    rw [List.getElem_append_left c] at v; exact v ▸ List.getElem_mem _
  rw [h.seeds _ _ _ apart, Sessions.avg_unif_set (X := Names G M) (Y := Fin 64 → Dig) (fun f c => f (.inr (j, y.i, c)))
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
    keys := fun r m p => (put_ne _ _ (by nofun)).trans (h.keys r m p)
    seeds := fun i s th w => (put_ne _ _ (fun c => w y (by simp) (by simpa using c.symm))).trans
      (h.seeds i s th fun x m => w x (List.mem_append_left _ m))
    mem := fun z w => (List.mem_append.1 w).elim (fun w => List.mem_append_left _ (h.mem z w)) fun w => by rw [List.mem_singleton.1 w]; simp
    mem' := fun x w => (List.mem_append.1 w).elim
      (fun w => (h.mem' x w).imp fun _ c => ⟨List.mem_append_left _ c.1, (put_ne _ _ (apart' x w)).trans c.2⟩)
      fun w => by rw [List.mem_singleton.1 w]; exact ⟨v, by simp, put_self ..⟩
    same := fun z m => (put_ne _ _ (fun w => m (by subst w; trivial))).trans (h.same z m) } fun f c => ?_).trans ?_)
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
end MoulinHelped.Sealed.OnBytes.Naming
