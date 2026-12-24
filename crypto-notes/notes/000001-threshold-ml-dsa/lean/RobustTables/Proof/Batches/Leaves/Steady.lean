import RobustTables.Proof.Batches.Leaves.Plan
import RobustTables.Proof.Ahead.Diag

/-! # The run of a party does not change between its lock and the taking of its result -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open RobustTools (Extra)
open RobustTables.Ahead (Ends)
namespace Steadily
variable {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} (X : G.Profile)

section Rules
variable {Q α β : Type} {R : Q → Type} {P : α → Prop}
theorem ends_then {q : Prog Q R β} {f : β → Prog Q R α} (h : ∀ b, Ends P (f b)) : Ends P (q >>= f) := (Ends.all q).bind fun b _ => h b
theorem ends_map {q : Prog Q R β} {f : β → α} (h : ∀ b, P (f b)) : Ends P (f <$> q) := ends_then (q := q) h
theorem ends_ite {c : Prop} {_ : Decidable c} {a b : Prog Q R α} (h : c → Ends P a) (h' : ¬ c → Ends P b) : Ends P (if c then a else b) := by
  split_ifs with e; exacts [h e, h' e]
theorem ends_elim {o : Option β} {a : Prog Q R α} {b : β → Prog Q R α} (h : o = none → Ends P a) (h' : ∀ y, o = some y → Ends P (b y)) :
    Ends P (o.elim a b) := by cases o; exacts [h rfl, h' _ rfl]
end Rules
theorem put_self {β : Type} (s : G.H → ℕ → β) (i n b) : Setting.put s i n b i n = b := by simp [Setting.put]
theorem put_ne {β : Type} (s : G.H → ℕ → β) {i n j k} (b) (h : (j, k) ≠ (i, n)) : Setting.put s i n b j k = s j k := by
  by_cases e : j = i
  · subst e; simp only [Setting.put, update_self]; exact update_of_ne (fun c => h (by rw [c])) _ _
  · simp only [Setting.put, update_of_ne e]

/-- The points of a run, from the secret state. -/
def points (x : E.Held) (j : G.H) (n : ℕ) : Option G.Result := (x.runs j n).map fun L => L.result (x.table L.req.prog) j
/-- A salt serves one run, the streams are named before the first run, and a result is that of a run which is ready. -/
structure Sound (m : E.Mem) (x : E.Held) : Prop where
  above : ∀ i n, x.count i < n → m.runs i n = none
  salted : ∀ i, x.salt i ≠ none → m.runs i (x.count i) = none ∧ x.known ≠ none
  known : ∀ i n, m.runs i n ≠ none → x.known ≠ none
  out : ∀ i n r, x.out i n = some r → (∃ u ∈ m.runs i n, u.phase = .ready) ∧ points x i n = some r
/-- The step changes the run `(i, n)` alone. -/
structure Local (i : G.H) (n : ℕ) (m : E.Mem) (x : E.Held) (m' : E.Mem) (x' : E.Held) : Prop where
  here : m'.runs i n ≠ none
  off : ∀ j k, (j, k) ≠ (i, n) → m'.runs j k = m.runs j k ∧ x'.runs j k = x.runs j k
  rest : x'.hid = x.hid ∧ x'.known = x.known ∧ x'.count = x.count ∧ x'.out = x.out
  salt : ∀ j, x'.salt j = x.salt j ∨ x'.salt j = none
/-- What a call keeps and tells. -/
def Post (a : E.Ask) (m : E.Mem) (x : E.Held) (r : E.Answer × E.Mem × E.Held) : Prop :=
  Sound r.2.1 r.2.2 ∧ ∀ T T', Kept ((m, x), T) (r.2, T') ∧ Says a ((m, x), T) r.1 (r.2, T')
variable {m m' : E.Mem} {x x' : E.Held} {i : G.H} {n : ℕ} {a : E.Ask} {y : E.Answer}

theorem Local.points (h : Local i n m x m' x') {j k} (e : (j, k) ≠ (i, n)) : points x' j k = points x j k := by
  simp only [Steadily.points, Extra.Held.table, h.rest.1, h.rest.2.1, (h.off j k e).2]
theorem Local.keeps (h : Local i n m x m' x') (s : Sound m x) (low : n ≤ x.count i) (named : x.known ≠ none) (used : x'.salt i = none ∨ m.runs i n ≠ none)
    (free : ∀ u ∈ m.runs i n, u.phase ≠ .locked ∧ u.phase ≠ .ready) : Sound m' x' ∧ ∀ T T', Kept ((m, x), T) ((m', x'), T') := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.rest
  refine ⟨⟨fun j k l => ?_, fun j l => ?_, fun _ _ _ => e₂ ▸ named, fun j k r l => ?_⟩, fun T T' => ⟨fun j k l => ?_, fun j k l => ?_⟩⟩
  · rw [e₃] at l
    rw [(h.off j k fun c => by cases c; omega).1]; exact s.above j k l
  · have l' : x.salt j ≠ none := fun c => l ((h.salt j).elim (·.trans c) id)
    rw [e₃, e₂, (h.off j _ fun c => ?_).1]
    · exact s.salted j l'
    · cases c; exact used.elim l fun u => u (s.salted _ l').1
  · rw [e₄] at l
    obtain ⟨⟨u, hu, v⟩, w⟩ := s.out j k r l
    have ne : (j, k) ≠ (i, n) := fun c => by cases c; exact (free u hu).2 v
    exact ⟨⟨u, (h.off j k ne).1 ▸ hu, v⟩, (h.points ne).trans w⟩
  · by_cases c : (j, k) = (i, n)
    · cases c; exact h.here
    · exact fun d => l ((h.off j k c).1.symm.trans d)
  · obtain ⟨u, hu, v⟩ := l
    have ne : (j, k) ≠ (i, n) := fun c => by cases c; exact v.elim (free u hu).1 (free u hu).2
    exact ⟨⟨u, (h.off j k ne).1.trans hu, v⟩, h.points ne⟩
/-- A step on a run that has not locked. -/
theorem Local.run (h : Local i n m x m' x') (s : Sound m x) {u} (e : m.runs i n = some u) (free : u.phase ≠ .locked ∧ u.phase ≠ .ready) :
    Sound m' x' ∧ ∀ T T', Kept ((m, x), T) ((m', x'), T') :=
  h.keeps s (not_lt.1 fun l => by rw [s.above i n l] at e; cases e) (s.known i n (by simp [e])) (.inr (by simp [e])) fun v hv => by
    cases e.symm.trans hv; exact free
theorem local_put {u x'} (e : m'.runs = Setting.put m.runs i n (some u)) (off : ∀ j k, (j, k) ≠ (i, n) → x'.runs j k = x.runs j k)
    (rest : x'.hid = x.hid ∧ x'.known = x.known ∧ x'.count = x.count ∧ x'.out = x.out) (salt : ∀ j, x'.salt j = x.salt j ∨ x'.salt j = none) :
    Local i n m x m' x' := ⟨by simp [e, put_self], fun j k c => ⟨e ▸ put_ne _ _ c, off j k c⟩, rest, salt⟩
theorem same (s : Sound m x) (e : m'.runs = m.runs) : Sound m' x ∧ ∀ T T', Kept ((m, x), T) ((m', x), T') :=
  ⟨⟨e ▸ s.above, e ▸ s.salted, e ▸ s.known, e ▸ s.out⟩, fun _ _ => ⟨fun j k l d => l (by rw [← d]; exact (congrFun₂ e j k).symm),
    fun j k ⟨u, hu, v⟩ => ⟨⟨u, (congrFun₂ e j k).trans hu, v⟩, rfl⟩⟩⟩
/-- The call acts on a run. -/
def Acts : E.Ask → Prop | .draw _ | .start .. | .result .. => False | _ => True
theorem post_of (h : Sound m' x' ∧ ∀ T T', Kept ((m, x), T) ((m', x'), T')) (acts : Acts a) (count : x'.count = x.count)
    (lock : ∀ k, y = .locked k → ∃ j n l, a = .list j n l ∧ ∃ u ∈ m'.runs j n, u.phase = .locked ∨ u.phase = .ready) : Post a m x (y, m', x') :=
  ⟨h.1, fun T T' => ⟨h.2 T T', fun _ e => (e ▸ acts : Acts (.draw _)).elim, fun _ => count, fun _ _ _ _ _ e => (e ▸ acts : Acts (.start ..)).elim, lock,
    fun _ _ _ e => (e ▸ acts : Acts (.result ..)).elim⟩⟩

variable {Q : Type} {R : Q → Type} (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (hash' : E.Hash → Prog Q R G.Dg)
theorem ends_commits (m : E.Mem) (i n check u) (x : E.Held) : Ends (fun r => (∃ v, r.2.1.runs = Setting.put m.runs i n (some v)) ∧ r.2.2 = x)
    (Extra.commits' X hash' (Extra.parties X hash) m i n check u x) :=
  ends_ite (fun _ => ends_then (q := Prog.via _ _) fun _ => ⟨⟨_, rfl⟩, rfl⟩) fun _ => ⟨⟨_, rfl⟩, rfl⟩
theorem ends_latches (m : E.Mem) (b) : Ends (fun r => r.2.runs = m.runs) (Extra.latches hash' False m b) := ends_map fun _ => rfl
/-- The secret state after a message: the run alone has moved. -/
def Moved (i : G.H) (n : ℕ) (x x' : E.Held) : Prop := (∀ j k, (j, k) ≠ (i, n) → x'.runs j k = x.runs j k) ∧
  (x'.hid = x.hid ∧ x'.known = x.known ∧ x'.count = x.count ∧ x'.out = x.out) ∧ ∀ j, x'.salt j = x.salt j ∨ x'.salt j = none
theorem Moved.refl : Moved i n x x := ⟨fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl rfl⟩
theorem ends_go (i n) (x : E.Held) : Ends (fun r => Moved i n x r.2) ((Extra.parties X hash).go i n x) :=
  ends_elim (fun _ => Moved.refl) fun _ _ => ends_map fun _ => ⟨fun _ _ c => put_ne _ _ c, ⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl rfl⟩
theorem ends_reply (i n e) (x : E.Held) : Ends (fun r => Moved i n x r.2) ((Extra.parties X hash).reply i n e x) :=
  ends_elim (fun _ => Moved.refl) fun _ _ => ends_map fun _ => ⟨fun _ _ c => put_ne _ _ c, ⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl rfl⟩

theorem ends_ask (s : Sound m x) (a : E.Ask) : Ends (Post a m x) (Extra.front X hash hash' (Extra.parties X hash) False (.inr a) (m, x)) := by
  have no (acts : Acts a) {y m'} (e : m'.runs = m.runs) (ne : ∀ k, y ≠ .locked k) : Post a m x (y, m', x) :=
    post_of (same s e) acts rfl fun k c => (ne k c).elim
  have go (acts : Acts a) {i n u v y m' x'} (e : m.runs i n = some u) (free : u.phase ≠ .locked ∧ u.phase ≠ .ready)
      (put : m'.runs = Setting.put m.runs i n (some v)) (mv : Moved i n x x') (ne : ∀ k, y ≠ .locked k) : Post a m x (y, m', x') :=
    post_of ((local_put put mv.1 mv.2.1 mv.2.2).run s e free) acts mv.2.1.2.2.1 fun k c => (ne k c).elim
  cases a with
  | fix k k' =>
    refine post_of ?_ trivial rfl nofun
    by_cases c : x.known = none
    · have none (i n) : m.runs i n = none := by_contra fun d => s.known i n d c
      refine ⟨⟨fun i n _ => none i n, fun i _ => ⟨none i _, nofun⟩, fun _ _ _ => nofun, fun i n r e => ?_⟩, fun T T' => ⟨fun _ _ l => l, fun j k l => ?_⟩⟩
      · obtain ⟨⟨u, hu, -⟩, -⟩ := s.out i n r e; rw [none] at hu; cases hu
      · obtain ⟨u, hu, -⟩ := l; cases (none j k).symm.trans hu
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 c
      have : ({ x with known := some (x.known.getD (k, k')) } : E.Held) = x := by rw [hv]; exact hv ▸ rfl
      exact this.symm ▸ same s rfl
  | draw i =>
    refine Ends.map (ends_ite (fun c => ends_map fun g => ⟨⟨fun j k l => s.above j k ?_, fun j l => ?_, s.known, s.out⟩, fun T T' =>
      ⟨⟨fun _ _ l => l, fun _ _ l => ⟨l, rfl⟩⟩, fun j e => by cases e; rfl, fun e => (e i rfl).elim, nofun, nofun, nofun⟩⟩) fun _ =>
      ⟨s, fun T T' => ⟨⟨fun _ _ l => l, fun _ _ l => ⟨l, rfl⟩⟩, fun _ _ => rfl, fun _ => rfl, nofun, nofun, nofun⟩⟩)
    · by_cases e : j = i
      · subst e; simp only [update_self] at l; omega
      · simpa only [update_of_ne e] using l
    · by_cases e : j = i
      · subst e; exact ⟨s.above _ _ (by simp), by simpa using Option.isSome_iff_ne_none.1 c.2⟩
      · simpa only [update_of_ne e] using s.salted j (by simpa only [update_of_ne e] using l)
  | start i t priv =>
    have no : Post (.start i t priv) m x (.refused, m, x) :=
      ⟨s, fun T T' => ⟨⟨fun _ _ l => l, fun _ _ l => ⟨l, rfl⟩⟩, nofun, fun _ => rfl, nofun, nofun, nofun⟩⟩
    simp only [Extra.front, Extra.parties]
    cases X.parse t with
    | none => exact no
    | some y =>
      dsimp only
      split_ifs with fits
      · have new := s.salted i (by rw [fits.2.1]; nofun)
        rw [LawfulMonad.bind_assoc]
        refine ends_then fun rid => Ends.map ((ends_commits X hash hash' m i _ false _ _).mono ?_)
        rintro ⟨h, m', x'⟩ ⟨⟨v, e⟩, rfl⟩
        have l (L) := local_put (x := x) (x' := { x with salt := update x.salt i none, runs := Setting.put x.runs i (x.count i) L }) e
          (fun _ _ c => put_ne _ _ c) ⟨rfl, rfl, rfl, rfl⟩ fun j => by
            by_cases c : j = i
            · subst c; exact .inr (update_self ..)
            · exact .inl (update_of_ne c ..)
        have k (L) := (l L).keeps s le_rfl new.2 (.inl (update_self ..)) fun u hu => by cases new.1.symm.trans hu
        exact ⟨(k _).1, fun T T' => ⟨(k _).2 T T', nofun, fun _ => rfl, fun _ _ _ _ _ c _ => by cases c; exact ⟨fun d => d new.1, (l none).here⟩, nofun, nofun⟩⟩
      · exact no
  | root i n ρ =>
    refine ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun _ => no trivial rfl fun k => ?_) fun _ => no trivial rfl nofun
    cases (m.tally.reveal _ i ρ).1 <;> nofun
  | list i n l =>
    refine ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun ph => ends_then fun r => ?_) fun _ => no trivial rfl nofun
    have free : u.phase ≠ .locked ∧ u.phase ≠ .ready := by rcases ph with ph | ph <;> rw [ph] <;> exact ⟨nofun, nofun⟩
    refine ends_ite (fun _ => no trivial rfl nofun) fun _ => ends_ite (fun _ => go trivial e free rfl Moved.refl nofun) fun _ => ends_ite
      (fun _ => Ends.map ((ends_latches hash' _ _).mono fun h c => ?_)) fun _ => (ends_latches hash' _ _).bind fun h c =>
        (ends_go X hash i n x).bind fun g mv => go trivial e free (congrArg (Setting.put · i n _) c) mv nofun
    exact post_of ((local_put (congrArg (Setting.put · i n _) c) (fun _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩ fun _ => .inl rfl).run s e free) trivial rfl
      fun _ _ => ⟨i, n, l, rfl, _, put_self .., .inl rfl⟩
  | reply i n t =>
    refine ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun ph => ?_) fun _ => no trivial rfl nofun
    have free : u.phase ≠ .locked ∧ u.phase ≠ .ready := by rw [ph]; exact ⟨nofun, nofun⟩
    refine ends_ite (fun _ => go trivial e free rfl Moved.refl nofun) fun _ => (ends_reply X hash i n t x).bind ?_
    rintro ⟨_ | ⟨v, _ | g⟩, x'⟩ mv
    · exact go trivial e free rfl mv nofun
    · refine Ends.map ((ends_commits X hash hash' m i n true _ x').mono ?_)
      rintro ⟨h, m', x''⟩ ⟨⟨v, c⟩, rfl⟩
      exact go trivial e free c mv nofun
    · exact go trivial e free rfl mv nofun
  | ready i n pre =>
    refine ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun ph => (ends_latches hash' _ _).bind fun r c =>
      ends_ite (fun _ => ?_) fun _ => no trivial c nofun) fun _ => no trivial rfl nofun
    have key {x' : E.Held} (a : x'.hid = x.hid) (b : x'.known = x.known) (d : x'.count = x.count) (f : x'.salt = x.salt) (g : x'.runs = x.runs)
        (o : ∀ j k r, x'.out j k = some r → x.out j k = some r ∨ (j, k) = (i, n) ∧ points x j k = some r) :
        Post (.ready i n pre) m x (.done, r.2.put i n { u with phase := .ready }, x') := by
      have pts : points x' = points x := by funext j k; simp only [points, Extra.Held.table, a, b, g]
      have here : (r.2.put i n { u with phase := .ready }).runs i n = some { u with phase := .ready } := put_self ..
      have off {j k} (ne : (j, k) ≠ (i, n)) : (r.2.put i n { u with phase := .ready }).runs j k = m.runs j k := (put_ne _ _ ne).trans (congrFun₂ c j k)
      have gone {j k} (l : m.runs j k = none) : (r.2.put i n { u with phase := .ready }).runs j k = none :=
        (off fun w => by cases w; cases e.symm.trans l).trans l
      refine post_of ⟨⟨fun j k l => gone (s.above j k (d ▸ l)), fun j l => ?_, fun _ _ _ => b ▸ s.known i n (by simp [e]), fun j k w l => ?_⟩,
        fun T T' => ⟨fun j k l => ?_, fun j k l => ⟨?_, congrFun₂ pts j k⟩⟩⟩ trivial d nofun
      · rw [d, b]; exact ⟨gone (s.salted j (f ▸ l)).1, (s.salted j (f ▸ l)).2⟩
      · rw [pts]
        by_cases ne : (j, k) = (i, n)
        · cases ne; exact ⟨⟨_, here, rfl⟩, (o _ _ w l).elim (fun l => (s.out _ _ w l).2) (·.2)⟩
        · obtain ⟨⟨v, hv, z⟩, z'⟩ := s.out j k w ((o j k w l).resolve_right fun z => ne z.1)
          exact ⟨⟨v, (off ne).trans hv, z⟩, z'⟩
      · by_cases ne : (j, k) = (i, n)
        · cases ne; exact fun z => by cases here.symm.trans z
        · exact fun z => l ((off ne).symm.trans z)
      · by_cases ne : (j, k) = (i, n)
        · cases ne; exact ⟨_, here, .inr rfl⟩
        · obtain ⟨v, hv, z⟩ := l; exact ⟨v, (off ne).trans hv, z⟩
    show Post _ m x (.done, _, (x.runs i n).elim x _)
    cases d : x.runs i n with
    | none => exact key rfl rfl rfl rfl rfl fun _ _ _ l => .inl l
    | some L =>
      refine key rfl rfl rfl rfl rfl fun j k w l => ?_
      by_cases ne : (j, k) = (i, n)
      · cases ne; exact .inr ⟨rfl, by rw [points, d]; exact (put_self ..).symm.trans l⟩
      · exact .inl ((put_ne _ _ ne).symm.trans l)
  | «open» i n =>
    refine ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun ph => ?_) fun _ => no trivial rfl nofun
    have free : u.phase ≠ .locked ∧ u.phase ≠ .ready := by rcases ph with ph | ph | ph <;> rw [ph] <;> exact ⟨nofun, nofun⟩
    refine go trivial e free rfl Moved.refl fun k => ?_
    dsimp only; cases x.runs i n <;> nofun
  | pads i n r => exact ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun _ => no trivial rfl nofun) fun _ => no trivial rfl nofun
  | entry i n => exact ends_elim (fun _ => no trivial rfl nofun) fun u e => ends_ite (fun _ => no trivial rfl nofun) fun _ => no trivial rfl nofun
  | result i n =>
    exact ⟨s, fun T T' => ⟨⟨fun _ _ l => l, fun _ _ l => ⟨l, rfl⟩⟩, nofun, fun _ => rfl, nofun, nofun, fun _ _ out e c => by
      cases e; exact (s.out i n out (Extra.Answer.result.inj c)).2⟩⟩
end Steadily
open Steadily

theorem steady : Steady := fun G _ E X => by
  refine ⟨fun w => Sound w.1.1 w.1.2, fun w hw => ?_, fun z w s r hr => ?_, fun a w s r hr => ?_⟩
  · obtain ⟨t, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    exact ⟨⟨fun _ _ _ => rfl, fun _ l => (l rfl).elim, fun _ _ l => (l rfl).elim, nofun⟩, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have e : Ends (fun r => r.2 = w.1) (parties E X (.inl z) w.1) := by rcases z with z | z <;> exact ends_map fun _ => rfl
    have := e.law _ _ y hy
    exact ⟨this ▸ s, this⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := (ends_ask X _ _ s a).law _ _ y hy
    exact ⟨this.1, this.2 w.2 y.2⟩

end RobustTables.Batch.Leaves
