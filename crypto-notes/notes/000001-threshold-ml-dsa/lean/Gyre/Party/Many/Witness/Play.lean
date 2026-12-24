import Gyre.Party.Many.Witness.Reach
import Gyre.Party.Many.Witness.Tame
/-! # Link keys, joins, the rounds of a batch and the newcomers, as moves of the game -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial Function
open Gyre.Party.Witness (Over step_kept)
variable {w : Cast} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {n : ℕ} {s : w.St}
  {seeds : List (Fin w.p.N × Bytes)} {procs : List (Proc w.p Member)} {disk : List (Entry w.p Share)}
  {c : Committee} {here : List ℕ} {a : ℕ → Fin w.p.N}

theorem Cast.Seated.inj (h : w.Seated c here a) {i j} (hi : i ∈ here) (hj : j ∈ here) (e : a i = a j) : i = j := by
  rw [← (h.honest i hi).2.1, e, (h.honest j hj).2.1]
theorem Cast.Seated.many (h : w.Seated c here a) : foreign w.κ w.ids c < c.T := by have := h.valid.2.1; have : _ ≤ _ := h.fit; omega

/-! ## Link keys and joins -/
theorem play_links (h : w.Seated c here a) {old : Option Committee} (par : c.parent = old.elim (zeros 64) (·.name w.O))
    (ho : ∀ o ∈ old, Formed w.p o ∧ o.Valid w.O) (new : ∀ x ∈ seeds, x.2 ≠ c.purpose w.O) (L : List ℕ) (nd : L.Nodup) (hL : L ⊆ here)
    (room : seeds.length + L.length ≤ w.K) (p : Played w wide H E Ends n (w.st seeds procs disk)) :
    Played w wide H E Ends (n + L.length) (w.st (seeds ++ L.map (a ·, c.purpose w.O)) procs disk) := by
  induction L using List.reverseRecOn with
  | nil => simpa using p
  | append_singleton L i ih =>
    obtain ⟨nd', -, no⟩ := List.nodup_append.1 nd
    have hi := hL (List.mem_append_right _ List.mem_cons_self)
    have sub : L ⊆ here := fun _ x => hL (List.mem_append_left _ x)
    rw [List.length_append, List.length_singleton] at room ⊢
    obtain ⟨r, hr⟩ := can_link (wide := wide) (H := H) (E := E) (Ends := Ends) (seeds := seeds ++ L.map (a ·, c.purpose w.O)) (procs := procs)
      (disk := disk) (h.honest i hi).1 h.formed (h.honest i hi).2.2 par ho (fun m => (List.mem_append.1 m).elim (new _ · rfl) fun m => by
        obtain ⟨j, hj, e⟩ := List.mem_map.1 m
        exact no j hj i List.mem_cons_self (h.inj (sub hj) hi (congrArg Prod.fst e))) (by simp; omega)
    simpa [add_assoc] using (ih nd' sub (by omega)).move hr trivial
theorem slot_eq (h : w.Seated c here a) {u : Bytes} (new : ∀ x ∈ seeds, x.2 ≠ u) (post) {i} (hi : i ∈ here) :
    (seeds ++ here.map (a ·, u) ++ post).idxOf? (a i, u) = some (seeds.length + here.idxOf i) := by
  have lt := List.idxOf_lt_length_of_mem hi
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simp; omega, by simp [List.getElem_append, lt], fun j hj e => ?_⟩
  rw [List.getElem_append_left (by simp; omega), List.getElem_append] at e
  split at e
  · exact new _ (List.getElem_mem _) (congrArg Prod.snd e)
  · rw [List.getElem_map] at e
    have := h.inj (List.getElem_mem _) hi (congrArg Prod.fst e)
    have := (congrArg here.idxOf this).symm.trans (h.nodup.idxOf_getElem ..)
    omega
/-- The process of member `i` of the first record, and the entry of a share that it makes. -/
def proc (w : Cast) (job : Job) (ys : ℕ → Member) (i : ℕ) : Proc w.p Member := ⟨w.a₁ i, w.slot₁ i, w.c₁, job, ys i⟩
def entry (w : Cast) (i : ℕ) (h : Share) : Entry w.p Share := ⟨w.a₁ i, w.slot₁ i, h, w.c₁, h.sharing.name, Fit w.κ w.ids w.c₁⟩
theorem play_joins (h : w.Seated w.c₁ w.here₁ w.a₁) {job x} {held : ℕ → Option Share} {c xs}
    (st : start w.O x w.me (fun i => w.link (w.slot₁ i)) Cast.fresh held w.here₁ = some (c, xs))
    (slot : ∀ i ∈ w.here₁, seeds.idxOf? (w.a₁ i, w.c₁.purpose w.O) = some (w.slot₁ i))
    (hh : ∀ i ∈ w.here₁, disk.find? (·.slot = w.slot₁ i) = (held i).map (entry w i) ∧ Job.task w.c₁ wide ((held i).map (·.sharing)) job = x ∧
      job.name = (held i).map (·.sharing.name))
    (next : ∀ d ∈ x.target, Formed w.p d ∧ Fit w.κ w.ids d) (L : List ℕ) (hL : L ⊆ w.here₁)
    (room : procs.length + L.length ≤ w.p.procs) (p : Played w wide H E Ends n (w.st seeds procs disk)) :
    Played w wide H E Ends (n + L.length) (w.st seeds (procs ++ L.map (proc w job xs)) disk) := by
  induction L using List.reverseRecOn with
  | nil => simpa using p
  | append_singleton L i ih =>
    have hi := hL (List.mem_append_right _ List.mem_cons_self)
    rw [List.length_append, List.length_singleton] at room ⊢
    obtain ⟨z, hz, e⟩ := Party.Witness.start_member st hi
    obtain ⟨r, hr⟩ := can_join (wide := wide) (H := H) (E := E) (Ends := Ends) (procs := procs ++ L.map (proc w job xs)) (z := z) (slot i hi) (hh i hi).1
      (by rw [Option.map_map]; exact (hh i hi).2.1) (by simp; omega) h.formed next (by rw [Option.map_map]; exact (hh i hi).2.2)
      (by rw [(h.honest i hi).2.1, Option.map_map]; exact Eq.trans (by cases held i <;> rfl) hz)
    simpa [add_assoc, proc, e] using (ih (fun _ x => hL (List.mem_append_left _ x)) (by omega)).move hr trivial

/-! ## Rounds -/
theorem set_map {β : Type} {l : List ℕ} (nd : l.Nodup) {i} (hi : i ∈ l) (f : ℕ → β) (v) : (l.map f).set (l.idxOf i) v = l.map (update f i v) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.length_map] at h2
  simp only [List.getElem_set, List.getElem_map, update_apply]
  exact if_congr ⟨fun e => by simp only [← e, List.getElem_idxOf], fun e => by rw [← e, nd.idxOf_getElem]⟩ rfl rfl
variable (w) in
/-- The processes of the batch follow the members `xs` of the honest run until they store a share, which then lies on the disk. -/
def Mid (st : Prop) (x : Task) (job : Job) (seeds : List (Fin w.p.N × Bytes)) (pre : List (Proc w.p Member)) (disk₀ : List (Entry w.p Share))
    (s : w.St) (xs : ℕ → Member) : Prop := ∃ (ys : ℕ → Member) (got : ℕ → Option Share) (disk : List (Entry w.p Share)),
  s = w.st seeds (pre ++ w.here₁.map (proc w job ys)) disk ∧ (∀ e, e ∈ disk ↔ e ∈ disk₀ ∨ ∃ i ∈ w.here₁, ∃ h ∈ got i, e = entry w i h) ∧
  ∀ i ∈ w.here₁, Plain st w.O x (ys i) ∧ Plain st w.O x (xs i) ∧
    (got i).elim (ys i = xs i ∧ (xs i).stored = none) fun h => st ∧ Over (xs i) ∧ ∀ y ∈ (xs i).stored, y.1 = h
variable {st : Prop} {x : Task} {job : Job} {pre : List (Proc w.p Member)} {disk₀ : List (Entry w.p Share)} {xs : ℕ → Member}
theorem long (k b) : (w.O.digest k b).length = 64 := List.length_ofFn
theorem Mid.congr (h : Mid w st x job seeds pre disk₀ s xs) {zs} (e : ∀ i ∈ w.here₁, zs i = xs i) : Mid w st x job seeds pre disk₀ s zs :=
  let ⟨ys, got, disk, a, b, c⟩ := h; ⟨ys, got, disk, a, b, fun i hi => e i hi ▸ c i hi⟩
section
variable (seat : w.Seated w.c₁ w.here₁ w.a₁) (prog : ∀ n s1 τ, Tame st (x.program H E n s1 τ)) (empty : st → disk₀ = [])
include seat prog empty
theorem Mid.deliver (h : Mid w st x job seeds pre disk₀ s xs) (p : Played w wide H E Ends n s) {i} (hi : i ∈ w.here₁) {b : Bytes}
    (short : b.length < 2 ^ 62) : ∃ s', Played w wide H E Ends (n + 1) s' ∧ Mid w st x job seeds pre disk₀ s'
      (update xs i (Member.step w.O H E Ends { xs i with stored := none } (some (w.me i)) b).2) := by
  obtain ⟨ys, got, disk, rfl, hd, all⟩ := h
  obtain ⟨py, px, own⟩ := all i hi
  have k := step_kept (O := w.O) (H := H) (E := E) (Ends := Ends) { xs i with stored := none } (some (w.me i)) b
  have py' := px.clear.step (Ends := Ends) long prog (some (w.me i)) short
  generalize hy : (Member.step w.O H E Ends { xs i with stored := none } (some (w.me i)) b).2 = y at k py' ⊢
  cases g : got i with
  | some h =>
    rw [g] at own
    refine ⟨_, p.mono (by omega), ys, got, disk, rfl, hd, fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | ne
    · rw [update_self, g]; exact ⟨py, py', own.1, (k.2 own.2.1).2, by rw [(k.2 own.2.1).1]; nofun⟩
    · rw [update_of_ne ne]; exact all j hj
  | none =>
    rw [g] at own
    have can (e : y.stored.isSome) : st := by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 e
      exact py'.elim (fun z => by rw [z.2.2.2] at ha; cases ha) fun z => (z.stored a ha).1
    obtain ⟨r, hr⟩ := can_deliver (wide := wide) (H := H) (E := E) (Ends := Ends) (seeds := seeds) (disk := disk) (n := pre.length + w.here₁.idxOf i)
      (procs := pre ++ w.here₁.map (proc w job ys)) (x := proc w job ys i) (y := y)
      (by simp [List.getElem?_append_right, List.getElem?_idxOf hi]) short
      (by rw [← hy, show ({ xs i with stored := none } : Member) = ys i by rw [own.1, ← own.2]]; rfl) fun e z hz => by
        obtain hz | ⟨j, hj, h, hh, rfl⟩ := (hd z).1 hz
        · rw [empty (can e)] at hz; cases hz
        have ne : j ≠ i := by rintro rfl; rw [g] at hh; cases hh
        exact ⟨fun e => ne ((List.idxOf_inj hj).1 e), fun e => ne (seat.inj hj hi e)⟩
    refine ⟨_, p.move hr short, update ys i { y with stored := none }, update got i (y.stored.map (·.1)),
      disk ++ y.stored.toList.map fun h => entry w i h.1, ?_, fun e => ?_, fun j hj => ?_⟩
    · rw [List.set_append_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, set_map seat.nodup hi]
      refine congrArg (fun f => w.st seeds (pre ++ List.map f w.here₁) (disk ++ y.stored.toList.map fun h => entry w i h.1)) (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | ne
      · simp [proc]
      · simp [proc, ne]
    · rw [List.mem_append, hd, or_assoc]
      refine or_congr_right ⟨?_, fun ⟨j, hj, h, hh, e⟩ => ?_⟩
      · rintro (⟨j, hj, h, hh, rfl⟩ | m)
        · exact ⟨j, hj, h, by rwa [update_of_ne (by rintro rfl; rw [g] at hh; cases hh)], rfl⟩
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 m
          exact ⟨i, hi, h.1, by rw [update_self, Option.mem_toList.1 hh]; rfl, rfl⟩
      · rcases eq_or_ne j i with rfl | ne
        · rw [update_self] at hh
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hh
          exact .inr (List.mem_map.2 ⟨z, Option.mem_toList.2 hz, e.symm⟩)
        · exact .inl ⟨j, hj, h, by rwa [update_of_ne ne] at hh, e⟩
    · rcases eq_or_ne j i with rfl | ne
      · simp only [update_self]
        refine ⟨py'.clear, py', ?_⟩
        cases e : y.stored with
        | none => exact ⟨by rw [← e], rfl⟩
        | some a => exact ⟨can (by simp [e]), (k.1 rfl).resolve_left (by simp [e]), by rintro _ ⟨⟩; rfl⟩
      · simp only [update_of_ne ne]; exact all j hj
theorem Mid.round (h : Mid w st x job seeds pre disk₀ s xs) (p : Played w wide H E Ends n s) {dec assemble} (c : Lead) :
    ∃ s', Played w wide H E Ends (n + w.here₁.length) s' ∧ Mid w st x job seeds pre disk₀ s' (round w.O H E Ends dec assemble w.me c xs).2.2 := by
  have form := round_member (O := w.O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) w.me c xs
  generalize (Party.round w.O H E Ends dec assemble w.me c xs).2.2 = zs at form ⊢
  suffices all : ∀ L : List ℕ, L.Nodup → L ⊆ w.here₁ → ∃ s', Played w wide H E Ends (n + L.length) s' ∧
      Mid w st x job seeds pre disk₀ s' fun i => if i ∈ L then zs i else xs i by
    obtain ⟨s', a, b⟩ := all _ seat.nodup fun _ => id
    exact ⟨s', a, b.congr fun i hi => (if_pos hi).symm⟩
  intro L nd hL
  induction L with
  | nil => exact ⟨s, p, h.congr fun _ _ => if_neg List.not_mem_nil⟩
  | cons i L ih =>
    obtain ⟨no, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨s', a, b⟩ := ih nd fun _ x => hL (List.mem_cons_of_mem _ x)
    rcases form i with e | ⟨v, short, e⟩
    · refine ⟨s', a.mono (by simp), b.congr fun j _ => ?_⟩
      by_cases d : j = i <;> simp [d, no, e]
    · obtain ⟨s'', a', b'⟩ := b.deliver seat prog empty a (hL List.mem_cons_self) short
      refine ⟨s'', a', b'.congr fun j _ => ?_⟩
      by_cases d : j = i <;> simp [d, no, e]
theorem Mid.drive {dec assemble} (k : ℕ) : ∀ {n s xs}, Mid w st x job seeds pre disk₀ s xs → Played w wide H E Ends n s → ∀ c : Lead,
    ∃ s', Played w wide H E Ends (n + k * w.here₁.length) s' ∧ Mid w st x job seeds pre disk₀ s' (drive w.O H E Ends dec assemble w.me k c xs).2.2 := by
  induction k with
  | zero => exact fun h p _ => ⟨_, p.mono (by omega), h⟩
  | succ k ih =>
    intro n s xs h p c
    obtain ⟨s', p', h'⟩ := h.round seat prog empty p (dec := dec) (assemble := assemble) c
    rw [Party.drive, Nat.succ_mul]
    split
    · next e => rw [e] at h'; exact (ih h' p' _).imp fun _ z => ⟨z.1.mono (by omega), z.2⟩
    · exact ⟨s', p'.mono (by omega), h'⟩
end
/-- The members have joined and hold no message yet. -/
theorem Mid.start {held c link} (e : start w.O x w.me link Cast.fresh held w.here₁ = some (c, xs)) :
    Mid w st x job seeds pre disk₀ (w.st seeds (pre ++ w.here₁.map (proc w job xs)) disk₀) xs :=
  ⟨xs, fun _ => none, disk₀, rfl, by simp, fun i hi => by
    obtain ⟨z, hz, e⟩ := Party.Witness.start_member e hi
    have := e ▸ plain_join (st := st) hz
    refine ⟨this, this, rfl, ?_⟩
    simp only [join] at hz
    split_ifs at hz
    rw [e, ← Option.some.inj hz]⟩

/-! ## Newcomers -/
variable (w) in
/-- The entry of newcomer `j`: its point of `Q` under the new name, in the tree of the old sharing. -/
def New (old new : Sharing) (Q : Fin 1280 → Fq[X]) (j : ℕ) (e : Entry w.p Share) : Prop :=
  e.party = w.a₂ j ∧ e.slot = w.slot₂ j ∧ e.held.sharing = new ∧ e.held.committee = (w.c₂ old).name w.O ∧ e.held.party = j ∧
    (e.held.s1 = fun t => (Q t).eval (j : Fq)) ∧ e.record = w.c₂ old ∧ e.root = old.name ∧ e.fit
theorem play_receives {old new : Sharing} {Q} (first : w.Seated w.c₁ w.here₁ w.a₁) (second : w.Seated (w.c₂ old) w.here₂ w.a₂) (ends : Ends old.rho)
    (ne : new.name ≠ old.name) (slot : ∀ j ∈ w.here₂, seeds.idxOf? (w.a₂ j, (w.c₂ old).purpose w.O) = some (w.slot₂ j))
    (olds : ∀ e ∈ disk₀, e.slot < w.here₁.length ∧ e.held.sharing = old ∧ e.root = old.name ∧ e.fit) {b : ℕ → Bytes}
    (gift : ∀ j ∈ w.here₂, 128 ≤ (b j).length ∧ (b j).length < 2 ^ 62 ∧ made w.O ((b j).take 64) (cut (b j) 64 64) old.rho old.t = new ∧
      ∃ y, receive w.O w.dec (identity w.κ w.ids (w.a₂ j) (List.ofFn (0 : Seed))) (w.x₂ wide old) j (w.link (w.slot₂ j)) none (b j) = .ok y ∧
        y.1.s1 = fun t => (Q t).eval (j : Fq)) {l} (p : Reach w wide H E Ends l (w.st seeds procs disk₀)) (L : List ℕ) (nd : L.Nodup) (hL : L ⊆ w.here₂) :
    ∃ more, Reach w wide H E Ends (l ++ L.map fun j => .receive (w.a₂ j) w.c₁ old (w.c₂ old) (b j) 0) (w.st seeds procs (disk₀ ++ more)) ∧
      List.Forall₂ (New w old new Q) L more := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨[], by simpa using p, .nil⟩
  | append_singleton L j ih =>
    obtain ⟨nd', -, no⟩ := List.nodup_append.1 nd
    have hj := hL (List.mem_append_right _ List.mem_cons_self)
    have sub : L ⊆ w.here₂ := fun _ x => hL (List.mem_append_left _ x)
    obtain ⟨more, p', all⟩ := ih nd' sub
    have each {e} (he : e ∈ more) : ∃ i ∈ w.here₂, i ≠ j ∧ New w old new Q i e := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have lt := all.length_eq ▸ hk
      exact ⟨L[k], sub (List.getElem_mem _), no _ (List.getElem_mem _) j List.mem_cons_self, List.Forall₂.get all lt hk⟩
    obtain ⟨l₁, l₂, nm, y, hy, val⟩ := gift j hj
    have at' := (second.honest j hj).2.1
    obtain ⟨r, hr⟩ := can_receive (wide := wide) (H := H) (E := E) (procs := procs) (disk := disk₀ ++ more) (y := y) (slot j hj)
      (fun e he => (List.mem_append.1 he).elim (fun x => by have := (olds e x).1; unfold Cast.slot₂; omega) fun x => by
        obtain ⟨i, hi, d, z⟩ := each x
        rw [z.2.1]; exact fun e => d ((List.idxOf_inj hi).1 (Nat.add_left_cancel e))) ⟨l₁, l₂⟩ ⟨first.formed, second.formed⟩ first.fit ends
      (fun e he u => (List.mem_append.1 he).elim (fun x => by rw [(olds e x).2.1, nm]; exact ne.symm) fun x => by
        obtain ⟨i, hi, d, z⟩ := each x
        exact (d (second.inj hi hj (z.1.symm.trans u))).elim) (at'.symm ▸ hy)
    obtain ⟨y₁, y₂, y₃⟩ := receive_ok rfl rfl hy
    refine ⟨more ++ [_], by simpa only [List.map_append, List.map_singleton, List.append_assoc] using Reach.move _ (r, _) p' trivial hr,
      List.rel_append all (.cons ⟨rfl, rfl, y₁.trans nm, y₂, y₃, val, rfl, ?_⟩ .nil)⟩
    cases e : (disk₀ ++ more).find? (·.held.sharing = old) with
    | none => exact ⟨rfl, trivial, second.fit⟩
    | some k =>
      have := List.find?_some e
      refine (List.mem_append.1 (List.mem_of_find?_eq_some e)).elim (fun x => ⟨(olds k x).2.2.1, (olds k x).2.2.2, second.fit⟩) fun x => ?_
      obtain ⟨i, -, -, z⟩ := each x
      exact ⟨z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2, second.fit⟩
end Gyre.Party.Many.Witness
