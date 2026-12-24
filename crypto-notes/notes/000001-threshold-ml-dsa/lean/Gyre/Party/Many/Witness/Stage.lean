import Gyre.Party.Many.Witness.Plot
/-! # Link keys, joins and the messages of an honest coordinator, as a given list of moves -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial Function
open Gyre.Party.Witness (Over step_kept)
variable {w : Cast} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {seeds : List (Fin w.p.N × Bytes)} {procs pre : List (Proc w.p Member)} {disk disk₀ : List (Entry w.p Share)}
  {ap : List (Fin w.p.N × Bytes × (Rho × Vec 6 Fq) × Bytes)} {n : ℕ} {l : List (Move w.p)} {s : w.St}
  {c : Committee} {here : List ℕ} {a : ℕ → Fin w.p.N} {slot : ℕ → ℕ} {job : Job} {me : ℕ → Identity} {xs : ℕ → Member}

theorem reach_links (h : w.Seated c here a) {old : Option Committee} (par : c.parent = old.elim (zeros 64) (·.name w.O))
    (ho : ∀ o ∈ old, Formed w.p o ∧ o.Valid w.O) (new : ∀ x ∈ seeds, x.2 ≠ c.purpose w.O) (p : Reach w wide H E Ends l (w.st seeds procs disk))
    (L : List ℕ) (nd : L.Nodup) (hL : L ⊆ here) (room : seeds.length + L.length ≤ w.K) :
    Reach w wide H E Ends (l ++ L.map (fun i => .link (a i) c old)) (w.st (seeds ++ L.map (a ·, c.purpose w.O)) procs disk) := by
  induction L using List.reverseRecOn with
  | nil => simpa using p
  | append_singleton L i ih =>
    obtain ⟨nd', -, no⟩ := List.nodup_append.1 nd
    have hi := hL (List.mem_append_right _ List.mem_cons_self)
    have sub : L ⊆ here := fun _ x => hL (List.mem_append_left _ x)
    rw [List.length_append, List.length_singleton] at room
    obtain ⟨r, hr⟩ := can_link (wide := wide) (H := H) (E := E) (Ends := Ends) (seeds := seeds ++ L.map (a ·, c.purpose w.O)) (procs := procs)
      (disk := disk) (h.honest i hi).1 h.formed (h.honest i hi).2.2 par ho (fun m => (List.mem_append.1 m).elim (new _ · rfl) fun m => by
        obtain ⟨j, hj, e⟩ := List.mem_map.1 m
        exact no j hj i List.mem_cons_self (h.inj (sub hj) hi (congrArg Prod.fst e))) (by simp; omega)
    simpa using Reach.move _ (r, _) (ih nd' sub (by omega)) trivial hr
variable (a slot c job) in
/-- The process of member `i`, whose caller has taken what it stored. -/
def seat (xs : ℕ → Member) (i : ℕ) : Proc w.p Member := ⟨a i, slot i, c, job, { xs i with stored := none }⟩
theorem start_dry {O x link fresh held d} (e : start O x me link fresh held here = some (d, xs)) {i} (hi : i ∈ here) : (xs i).stored = none := by
  obtain ⟨z, hz, e⟩ := Party.Witness.start_member e hi
  simp only [join] at hz
  split_ifs at hz
  rw [e, ← Option.some.inj hz]
theorem reach_joins (h : w.Seated c here a) (hme : ∀ i, me i = identity w.κ w.ids (a i) []) {x held d}
    (st : start w.O x me (fun i => w.link (slot i)) Cast.fresh held here = some (d, xs)) (at' : ∀ i ∈ here, seeds.idxOf? (a i, c.purpose w.O) = some (slot i))
    (hh : ∀ i ∈ here, (disk.find? (·.slot = slot i)).map (·.held) = held i ∧ Job.task c wide ((held i).map (·.sharing)) job = x ∧
      job.name = (held i).map (·.sharing.name)) (next : ∀ d ∈ x.target, Formed w.p d ∧ Fit w.κ w.ids d)
    (p : Reach w wide H E Ends l (w.st seeds procs disk)) (L : List ℕ) (hL : L ⊆ here) (room : procs.length + L.length ≤ w.p.procs) :
    Reach w wide H E Ends (l ++ L.map (fun i => .join (a i) c job)) (w.st seeds (procs ++ L.map (seat c a slot job xs)) disk) := by
  induction L using List.reverseRecOn with
  | nil => simpa using p
  | append_singleton L i ih =>
    have hi := hL (List.mem_append_right _ List.mem_cons_self)
    rw [List.length_append, List.length_singleton] at room
    obtain ⟨z, hz, e⟩ := Party.Witness.start_member st hi
    obtain ⟨h₁, h₂, h₃⟩ := hh i hi
    obtain ⟨r, hr⟩ := can_join (wide := wide) (H := H) (E := E) (Ends := Ends) (procs := procs ++ L.map (seat c a slot job xs)) (z := z) (job := job) (x := x)
      (at' i hi) rfl (by rw [← h₂, ← h₁, Option.map_map]; rfl) (by simp; omega) h.formed next (by rw [h₃, ← h₁, Option.map_map]; rfl)
      (by rw [(h.honest i hi).2.1, h₁, ← hme]; exact hz)
    rw [← e, show xs i = { xs i with stored := none } by rw [← start_dry st hi]] at hr
    simpa [seat] using Reach.move _ (r, _) (ih (fun _ x => hL (List.mem_append_left _ x)) (by omega)) trivial hr
theorem can_take {x : Proc w.p Member} (hx : procs[n]? = some x) {u : Bytes} (short : u.length < 2 ^ 62) {y}
    (hy : (x.member.step w.O H E Ends (some (identity w.κ w.ids x.party [])) u).2 = y)
    (free : y.stored.isSome → ∀ h ∈ disk, h.slot ≠ x.slot ∧ h.party ≠ x.party) :
    ∃ r, (r, (⟨seeds, procs.set n { x with member := { y with stored := none } },
        disk ++ y.stored.toList.map fun h => ⟨x.party, x.slot, h.1, x.record, h.1.sharing.name, Fit w.κ w.ids x.record⟩, [], ap, []⟩ : w.St)) ∈
      (Env.closed.law (w.answer wide H E Ends (.deliver n u) ⟨seeds, procs, disk, [], ap, []⟩)).support := by
  have held (k) : (⟨seeds, procs, disk, [], ap, []⟩ : w.St).held k = disk.find? (·.slot = k) := held_eq (seeds := seeds) (procs := procs) k
  simp only [Cast.answer, answer, machine]
  rw [if_neg (by simpa using short)]
  erw [hx]
  simp only [Option.elim_some, held, hy, Member.takeShare]
  cases e : y.stored with
  | none => exact ⟨(x.member.step w.O H E Ends (some (identity w.κ w.ids x.party [])) u).1, of_eq (by simp; exact List.append_nil _)⟩
  | some h =>
    have := free (by simp [e])
    have no : disk.find? (·.slot = x.slot) = none := List.find?_eq_none.2 fun k hk => by simpa using (this k hk).1
    have fresh : ¬ (⟨seeds, procs, disk, [], ap, []⟩ : w.St).had (·.sharing) x.party h.1.sharing.name := fun ⟨k, hk, a, _⟩ => (this k hk).2 a
    exact ⟨pure h.2, of_eq (by simp [no, Option.filter, fresh]; rfl)⟩
theorem seat_at {i} (hi : i ∈ here) : (pre ++ here.map (seat c a slot job xs))[pre.length + here.idxOf i]? = some (seat c a slot job xs i) := by
  simp [List.getElem?_append_right, List.getElem?_idxOf hi]
theorem seat_set (nd : here.Nodup) {i} (hi : i ∈ here) (y : Member) : (pre ++ here.map (seat c a slot job xs)).set (pre.length + here.idxOf i)
    { seat c a slot job xs i with member := { y with stored := none } } = pre ++ here.map (seat c a slot job (update xs i y)) := by
  rw [List.set_append_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, set_map nd hi]
  refine congrArg (fun f => pre ++ List.map f here) (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | ne
  · simp [seat]
  · simp [seat, ne]
variable (seeds pre disk₀ ap c here a slot job) in
/-- The processes of the batch are the members `xs` of the honest run, which meet `I`, and the shares that they have stored lie on the disk. They store only if `st` holds. -/
def Stage (I : Member → Prop) (st : Prop) (s : w.St) (xs : ℕ → Member) : Prop := ∃ (got : ℕ → Option Share) (disk : List (Entry w.p Share)),
  s = ⟨seeds, pre ++ here.map (seat c a slot job xs), disk, [], ap, []⟩ ∧ (¬ st → disk = disk₀) ∧
  (∀ e, e ∈ disk ↔ e ∈ disk₀ ∨ ∃ i ∈ here, ∃ h ∈ got i, e = ⟨a i, slot i, h, c, h.sharing.name, Fit w.κ w.ids c⟩) ∧
  ∀ i ∈ here, I (xs i) ∧ (got i).elim ((xs i).stored = none) fun h => st ∧ Over (xs i) ∧ ∀ y ∈ (xs i).stored, y.1 = h
variable {I : Member → Prop} {st : Prop}
theorem Stage.congr (h : Stage seeds pre disk₀ ap c here a slot job I st s xs) {zs} (e : ∀ i ∈ here, zs i = xs i) :
    Stage seeds pre disk₀ ap c here a slot job I st s zs :=
  let ⟨got, disk, p, q, r, t⟩ := h
  ⟨got, disk, by rw [p, List.map_congr_left (g := seat c a slot job zs) fun i hi => by rw [seat, seat, e i hi]], q, r, fun i hi => e i hi ▸ t i hi⟩
theorem Stage.first (h : ∀ i ∈ here, I (xs i) ∧ (xs i).stored = none) :
    Stage seeds pre disk₀ ap c here a slot job I st ⟨seeds, pre ++ here.map (seat c a slot job xs), disk₀, [], ap, []⟩ xs :=
  ⟨fun _ => none, disk₀, rfl, fun _ => rfl, by simp, h⟩
theorem length_sends {base} : ∀ n d xs, (w.sends H E Ends assemble me here base n d xs).length ≤ n * here.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, d, xs => by
    rw [Cast.sends, List.length_append, Nat.succ_mul, Nat.add_comm]
    refine Nat.add_le_add ?_ (List.length_filterMap_le ..)
    split
    exacts [length_sends .., Nat.zero_le _]
section
variable (nd : here.Nodup) (inj : ∀ i ∈ here, ∀ j ∈ here, slot i = slot j ∨ a i = a j → i = j) (hme : ∀ i, me i = identity w.κ w.ids (a i) [])
  (keep : ∀ x id (u : Bytes), u.length < 2 ^ 62 → I x → I (Member.step w.O H E Ends { x with stored := none } (some id) u).2)
  (dry : ∀ x, I x → x.stored.isSome → st) (empty : st → disk₀ = [])
include nd inj hme keep dry empty
theorem Stage.deliver (h : Stage seeds pre disk₀ ap c here a slot job I st s xs) (p : Reach w wide H E Ends l s) {i} (hi : i ∈ here) {u : Bytes}
    (short : u.length < 2 ^ 62) : ∃ s', Reach w wide H E Ends (l ++ [.deliver (pre.length + here.idxOf i) u]) s' ∧
      Stage seeds pre disk₀ ap c here a slot job I st s' (update xs i (Member.step w.O H E Ends { xs i with stored := none } (some (me i)) u).2) := by
  obtain ⟨got, disk, rfl, same, hd, all⟩ := h
  obtain ⟨px, own⟩ := all i hi
  have k := step_kept (O := w.O) (H := H) (E := E) (Ends := Ends) { xs i with stored := none } (some (me i)) u
  have py := keep _ (me i) u short px
  generalize hy : (Member.step w.O H E Ends { xs i with stored := none } (some (me i)) u).2 = y at k py ⊢
  have first (e : y.stored.isSome) : got i = none := by
    cases g : got i with
    | none => rfl
    | some h => rw [g] at own; rw [(k.2 own.2.1).1] at e; cases e
  obtain ⟨r, hr⟩ := can_take (wide := wide) (H := H) (E := E) (Ends := Ends) (seeds := seeds) (disk := disk) (ap := ap) (y := y)
    (seat_at (pre := pre) (c := c) (a := a) (slot := slot) (job := job) (xs := xs) hi) short (by rw [← hy, hme]; rfl) fun e z hz => by
      obtain hz | ⟨j, hj, h, hh, rfl⟩ := (hd z).1 hz
      · rw [empty (dry _ py e)] at hz; cases hz
      have ne : j ≠ i := by rintro rfl; rw [first e] at hh; cases hh
      exact ⟨fun e => ne (inj j hj i hi (.inl e)), fun e => ne (inj j hj i hi (.inr e))⟩
  rw [seat_set nd hi] at hr
  refine ⟨_, .move _ (r, _) p short hr, ?_⟩
  cases e : y.stored with
  | none =>
    refine ⟨got, _, rfl, fun z => by simpa using same z, fun z => by simpa using hd z, fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | ne
    · rw [update_self]
      refine ⟨py, ?_⟩
      cases g : got j <;> rw [g] at own
      exacts [e, ⟨own.1, (k.2 own.2.1).2, by rw [e]; nofun⟩]
    · rw [update_of_ne ne]; exact all j hj
  | some b =>
    have g := first (by simp [e])
    refine ⟨update got i (some b.1), _, rfl, fun z => absurd (dry _ py (by simp [e])) z, fun z => ?_, fun j hj => ?_⟩
    · rw [List.mem_append, hd, or_assoc]
      refine or_congr_right ⟨?_, fun ⟨j, hj, h, hh, z⟩ => ?_⟩
      · rintro (⟨j, hj, h, hh, rfl⟩ | m)
        · exact ⟨j, hj, h, by rwa [update_of_ne (by rintro rfl; rw [g] at hh; cases hh)], rfl⟩
        · exact ⟨i, hi, b.1, by rw [update_self]; rfl, List.mem_singleton.1 m⟩
      · rcases eq_or_ne j i with rfl | ne
        · rw [update_self] at hh; cases hh; exact .inr (List.mem_singleton.2 z)
        · exact .inl ⟨j, hj, h, by rwa [update_of_ne ne] at hh, z⟩
    · rcases eq_or_ne j i with rfl | ne
      · simp only [update_self]
        exact ⟨py, dry _ py (by simp [e]), (k.1 rfl).resolve_left (by simp [e]), by rw [e]; rintro _ ⟨⟩; rfl⟩
      · simp only [update_of_ne ne]; exact all j hj
theorem Stage.drive (k : ℕ) : ∀ {l s xs}, Stage seeds pre disk₀ ap c here a slot job I st s xs → Reach w wide H E Ends l s → ∀ d : Lead,
    ∃ s', Reach w wide H E Ends (l ++ w.sends H E Ends assemble me here pre.length k d xs) s' ∧
      Stage seeds pre disk₀ ap c here a slot job I st s' (drive w.O H E Ends w.dec assemble me k d xs).2.2 := by
  induction k with
  | zero => exact fun h p _ => ⟨_, by simpa [Cast.sends] using p, h⟩
  | succ k ih =>
    intro l s xs h p d
    have form (i) : (round w.O H E Ends w.dec assemble me d xs).2.2 i = xs i ∨ ∃ u, d.outgoing.find? (·.1 = i) = some u ∧ u.2.length < 2 ^ 62 ∧
        (round w.O H E Ends w.dec assemble me d xs).2.2 i = (Member.step w.O H E Ends { xs i with stored := none } (some (me i)) u.2).2 := by
      simp only [Party.round]
      split_ifs with t
      · dsimp only
        cases e : d.outgoing.find? (·.1 = i) with
        | none => exact .inl rfl
        | some u => exact .inr ⟨u, rfl, t.2.1 u (List.mem_of_find?_eq_some e), rfl⟩
      · exact .inl rfl
    rw [Cast.sends, Party.drive, ← List.append_assoc]
    generalize Party.round w.O H E Ends w.dec assemble me d xs = r at form ⊢
    suffices all : ∀ L : List ℕ, L.Nodup → L ⊆ here → ∃ s', Reach w wide H E Ends (l ++ L.filterMap fun i => if r.2.2 i = xs i then none else
        (d.outgoing.find? (·.1 = i)).map fun u => .deliver (pre.length + here.idxOf i) u.2) s' ∧
        Stage seeds pre disk₀ ap c here a slot job I st s' fun i => if i ∈ L then r.2.2 i else xs i by
      obtain ⟨s', p', h'⟩ := all _ nd fun _ => id
      replace h' := h'.congr (zs := r.2.2) fun i hi => (if_pos hi).symm
      obtain ⟨ev, d', zs⟩ := r
      cases ev
      case next => exact ih h' p' d'
      all_goals exact ⟨s', by simpa using p', h'⟩
    intro L ndL hL
    induction L using List.reverseRecOn with
    | nil => exact ⟨s, by simpa using p, h.congr fun _ _ => if_neg List.not_mem_nil⟩
    | append_singleton L i more =>
      obtain ⟨nd', -, no⟩ := List.nodup_append.1 ndL
      have out : i ∉ L := fun m => no i m i List.mem_cons_self rfl
      obtain ⟨s', p', h'⟩ := more nd' fun _ x => hL (List.mem_append_left _ x)
      rw [List.filterMap_append, ← List.append_assoc, List.filterMap_cons, List.filterMap_nil]
      by_cases e : r.2.2 i = xs i
      · refine ⟨s', by simpa [e] using p', h'.congr fun j _ => ?_⟩
        by_cases z : j = i <;> simp [z, out, e]
      · obtain ⟨u, hu, short, e'⟩ := (form i).resolve_left e
        obtain ⟨s'', p'', h''⟩ := h'.deliver nd inj hme keep dry empty p' (hL (List.mem_append_right _ List.mem_cons_self)) short
        refine ⟨s'', by simpa only [if_neg e, hu, Option.map_some] using p'', h''.congr fun j _ => ?_⟩
        by_cases z : j = i <;> simp [z, out, e']
end
end Gyre.Party.Many.Witness
