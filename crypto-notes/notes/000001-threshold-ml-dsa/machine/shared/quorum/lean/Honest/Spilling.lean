import Honest.Plays
import Moulin.LosesHeard
/-! Control of the test exposed of Moulin/Heard: the program with another entry for disputes, after an honest key generation. No theorem on security uses it. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical Skel Control

/-- The program, but a call of a dispute reveals the stored share. -/
def spilling (e : Entry) : Lang.Proc := if e = .hear then ⟨Toy.head, Toy.spill, .lit 0⟩ else JCode.entry e
def unheard (c : Move) : Prop := match c.1 with | .make _ | .call .. => True | .start _ e .. => e ≠ .hear | _ => False
variable {O : Oracle} {W : Num → Com} {h : ∀ d, (W d).Fit} {o : Ops} {J : Job}
attribute [local irreducible] JCode.entry in
theorem runs_spilling : ∀ {l w w'}, (∀ c ∈ l, unheard c) → Runs O (codeMachine JCode.entry) W w l w' → Runs O (codeMachine spilling) W w l w'
  | [], _, _, _, a => a
  | (c, x) :: l, w, _, u, ⟨r, a, b, d⟩ => by
    refine ⟨r, ?_, b, runs_spilling (fun c m => u c (List.mem_cons_of_mem _ m)) d⟩
    have k := u _ List.mem_cons_self
    have e : ∀ e, e ≠ .hear → (codeMachine spilling).exec e = (codeMachine JCode.entry).exec e := fun e z => by
      simp only [codeMachine, spilling, if_neg z]
    have s : see (codeMachine spilling) = see (codeMachine JCode.entry) := funext fun v => by cases v <;> rfl
    have z : (codeMachine spilling).blank = (codeMachine JCode.entry).blank := rfl
    cases c with
    | make p => simpa only [Moulin.step, e .make nofun, s, z] using a
    | start p e' _ _ _ _ _ => simpa only [Moulin.step, World.run, e e' k, s, z] using a
    | call j e' _ _ =>
      by_cases n : e' = .hear
      · subst n
        simp only [Moulin.step] at a ⊢
        split <;> simp_all
      · simpa only [Moulin.step, World.run, e e' n, s] using a
    | _ => exact k.elim
theorem moves_unheard (U : Setup) (e : ∀ i, J.entry i ≠ .hear) (b : Nat) : ∀ n, ∀ c ∈ J.moves O W o U b n, unheard c
  | 0, _, m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact e i
  | n + 1, c, m => (List.mem_append.1 m).elim (moves_unheard U e b n c) fun m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; trivial
/-- The key toward l in a stored share of the program is its pair key. -/
theorem keyTo_file {p : Party} {x : File} (f : FileOk W p x) {l : Fin 128} (hl : l.val < (comAt W p.1).N ∧ l ≠ p.2) :
    Moulin.keyTo (fileSec W p x) l.val = x.pk (oldId l) := by
  have len : ∀ j : Fin 128, (if j.val < (comAt W p.1).N ∧ j ≠ p.2 then x.pk (oldId j) else List.replicate 64 0).length = 64 := fun j => by
    split
    · next z => exact (f.pk j z.1 z.2).1
    · exact List.length_replicate
  have cut : ∀ (g : Fin 128 → Bytes) (L : List (Fin 128)) (n : Nat) (a), (∀ j, (g j).length = 64) → L[n]? = some a → ((L.flatMap g).drop (64 * n)).take 64 = g a := by
    intro g L
    induction L with
    | nil => intro n a _ z; cases z
    | cons b L ih =>
      intro n a hg z
      cases n with
      | zero => cases z; exact List.take_left' (hg _)
      | succ n => rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hg _)]; exact ih n a hg z
  rw [Moulin.keyTo, fileSec, ← List.drop_drop, List.drop_left' (by rw [length_body, f.share.1, f.share.2]; rfl), cut _ _ _ l len (by simp), if_pos hl]
/-- **A program that shows a stored share loses.** With no corrupt party, and for some coins at each Make: after a key generation that reports, each call of
kind 3 on the name of a stored share, with an honest accuser, is exposed with the flag down. The program itself is not exposed on such a call that is
addressed to another index, which it refuses unread. -/
theorem spilling_loses (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) {fl y k}
    (R : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k) :
    ∃ w, Runs O (codeMachine spilling) W (start _) (J.opening O W o (setup W h)) w ∧ Runs O (codeMachine JCode.entry) W (start _) (J.opening O W o (setup W h)) w ∧
      ∀ i ∈ ((setup W h).par J.C.hd).S, ∀ F, fl i = some F → ∀ inp : Octets, inp.nat.take 64 = bytesOf F.name → inp.nat[65]? = some 3 →
        Honest W (J.old, inp.nat.getD 131 0) →
        (∃ r, Gives O (Moulin.step (codeMachine spilling) W w (.hear (J.who i) inp)) r ∧ r.2.flag = false ∧ exposed W r.2 (J.who i, inp, i.val) r.1) ∧
        (inp.nat[64]? ≠ some i.val → ∃ r, Gives O (Moulin.step (codeMachine JCode.entry) W w (.hear (J.who i) inp)) r ∧ ¬ exposed W r.2 (J.who i, inp, i.val) r.1) := by
  obtain ⟨w, a1, a2, -, a4, -, a6⟩ := opening_run (code := JCode.entry) S hk hb fun _ _ => rfl
  have pf := places_facts S (by rw [hk]; nofun)
  have u : ¬ World.NoGood W { w with flag := false } := fun z => by
    obtain ⟨P, p, P', p', -, e, c, d⟩ := (needs_honest W _ h).2 a2.said z
    refine d (single ?_ P p P' p' e c)
    rw [a4, List.map_map]
    exact Basics.nodup_map pf.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1
  refine ⟨w, runs_spilling (fun c m => (List.mem_append.1 m).elim (fun m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; trivial)
    (moves_unheard _ (fun i => by rw [Job.entry, hk]; nofun) _ _ c)) a1, a1, fun i m F e inp n k3 ha => ?_⟩
  obtain ⟨-, -, -, F', e', ok, f⟩ := R i m
  obtain rfl : F' = F := Option.some.inj (e'.symm.trans e)
  have mp : i ∈ ((setup W h).par J.C.hd).places := List.mem_append_left _ m
  obtain ⟨z, f1, f2⟩ := Option.map_eq_some_iff.1 ((a6 i mp).trans f)
  obtain ⟨l1, l2, l3⟩ := pf.2 i mp
  have sl : J.partySlot i = ((J.old : Nat), ⟨i.val, l1⟩) := by rw [Job.partySlot, l3]; exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt l1))
  have ip : w.input W (J.who i) .batch 0 inp.nat = some (J.bytesOfFile W i F') := by
    simp only [World.input]
    rw [find_filter f1 (decide_eq_true (by
      rw [f2, n, Job.bytesOfFile, filePub]; simp only [List.append_assoc]; exact List.take_left' (length_bytesOf _))), Option.map_some, f2]
  have go : ∀ code : Entry → Lang.Proc, ∀ l, marks O (code .hear) [[], [], inp.nat, (J.bytesOfFile W i F').1, (J.bytesOfFile W i F').2, []] = l →
      Ev.fault ∉ l → orderly l → ∃ t, Toy.bare t = l.map (see (codeMachine code)) ∧
        Gives O (Moulin.step (codeMachine code) W w (.hear (J.who i) inp)) (.seen t, { w with flag := false }) := fun code l e h1 h2 => by
    refine ⟨_, (Toy.bare_see _).trans (congrArg _ e), ?_⟩
    simp only [Moulin.step, ip]
    rw [← Toy.flag_down e h1 h2, ← a2.flag]
    exact (events_gives O _ _).map _
  constructor
  · obtain ⟨t, b, g⟩ := go spilling _ Toy.marks_spill (by simp) List.mem_cons_self
    refine ⟨_, g, rfl, .inr ⟨u, .inl ⟨k3, ha, t, rfl, .inr ⟨(J.bytesOfFile W i F').2, (List.mem_filter.1 (b ▸ List.mem_cons_self : _ ∈ Toy.bare t)).1, fun z => ?_⟩⟩⟩⟩
    have := congrArg List.length z
    rw [Job.bytesOfFile, fileSec, List.length_append, length_body, ok.share.1, ok.share.2] at this
    simp [lenP] at this; omega
  · intro ne
    obtain ⟨_, r, -⟩ := refines
    have q := r.hear W O o h S.1 J.old ⟨i.val, l1⟩ F' inp.nat l2 (sl ▸ ok) n.symm (fun x m => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 m; exact a.isLt)
    simp only [hear, hearRead, if_pos ne, ← sl] at q
    obtain ⟨t, b, g⟩ := go JCode.entry _ rfl q.1 q.2.2.2
    refine ⟨_, g, ?_⟩
    rintro (z | ⟨-, ⟨-, -, t', z, c⟩ | ⟨_, _, z, -⟩⟩)
    · cases z
    · cases z
      rcases c with ⟨x, m, c⟩ | ⟨x, m, c⟩
      · rw [Toy.replies_bare, b] at m
        obtain ⟨v, m1, z⟩ := List.mem_filterMap.1 m
        obtain ⟨v', m2, rfl⟩ := List.mem_map.1 m1
        clear m m1
        cases v' <;> cases z
        have k := q.2.2.1.subst (motive := (_ ∈ ·)) (List.mem_filterMap.2 ⟨_, m2, rfl⟩)
        exact c (Prod.mk.inj (List.mem_singleton.1 k)).1
      · have m : Ev.reveal x ∈ Toy.bare t := List.mem_filter.2 ⟨m, rfl⟩
        rw [b] at m
        obtain ⟨v, m, z⟩ := List.mem_map.1 m
        cases v <;> cases z
        have := q.2.1.subset (List.mem_filterMap.2 ⟨_, m, rfl⟩)
        have e : Spec.shown .hear .quiet = [[0]] := if_neg (by decide)
        exact c (List.mem_singleton.1 (e ▸ this))
    · dsimp only [Job.who] at z; exact z rfl
end Threshold.Moulin.Hon

/-- info: 'Threshold.Moulin.Hon.keyTo_file' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.keyTo_file
/-- info: 'Threshold.Moulin.Hon.spilling_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.spilling_loses
