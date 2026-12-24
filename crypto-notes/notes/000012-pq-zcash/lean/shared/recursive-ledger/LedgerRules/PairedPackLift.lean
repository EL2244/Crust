import LedgerRules.PairedPackPrivacy
/-! phi reads a run of the design as a run of the tally, two steps for one: pack v is the pair 2v, 2v + 1, its forms of even and of odd index. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.IndexedForms
open LedgerRules.Priv LedgerRules.AllowedLeakage
open AnchorStamps (low mrg HB FR stamp_iff low_dm)
/-- an empty slot -/
def void : Ev := .absorb 0 0 0 true
variable (t : AllowedLeakage.Tab)
def has (u : Nat) : Bool := !(t.pack u).1.forms.isEmpty
/-- part j of a stranger's step. A lift past the part's index stops at the last block of that index on the branch. A cut that the tally
    does not take is a new merge of the payments that stay, if each is at hand alone. -/
def part (v s tip j : Nat) (ok : Bool) (op : AggOp) (args : List Nat) : Ev :=
  let l := args.map (2 * · + j); let k := l.headD 0; let c u := (t.node (t.pack u).1.anchor).cls; let fs u := (t.pack u).1.forms
  match op with
  | .merge => if l.any (has t) then .agg (2 * v + j) s tip .merge (l.filter (has t)) ok else void
  | .lift d => let path := (t.node tip).path; let e := (t.node (t.pack k).1.anchor).tag
    if has t k then .agg (2 * v + j) s tip (.lift (if (t.node (path.getD d 0)).tag ≤ e then d else path.findIdx fun a => (t.node a).tag = e)) l ok else void
  | .cut => let r := l.tail.filter (has t); let st := (fs k).filter fun f => !(r.flatMap fs).any (CoreLeakView.same f)
    let one := st.filterMap fun f => (List.range t.packs.length).find? fun u => (t.pack u).2 = 0 && c u = c k && (fs u).length = 1 && (fs u).all (CoreLeakView.same f)
    if st.isEmpty then void else if st.length = (fs k).length then .agg (2 * v + j) s tip .merge [k] ok
    else if (r.length = 1 && r.all fun u => c u = c k && (fs u).all fun f => (fs k).tail.any (sameForm f)) || one.length != st.length then .agg (2 * v + j) s tip .cut (k :: r) ok
    else .agg (2 * v + j) s tip .merge one ok
/-- the parts of v that hold a form; h v: parity of the index of v's first form -/
def parts (h : Nat → Nat) (v : Nat) : List Nat := let l := [2 * v + h v, 2 * v + 1 - h v].filter (has t); if l.isEmpty then [2 * v] else l
def phiE (h : Nat → Nat) : Ev → Ev × Ev
  | .prove v r fee tip a e hp ok => let j := (t.node a).tag % 2; let x := Ev.prove (2 * v + j) r fee tip a e (hp.map (2 * · + j)) ok; if j = 0 then (x, void) else (void, x)
  | .agg v s tip op args ok => (part t v s tip 0 ok op args, part t v s tip 1 ok op args)
  | .send v l => (.send ((parts t h v).headD 0) l, (((parts t h v)[1]?).map (.send · [])).getD .nop)
  | .block b p e vs fs hon ok => (.block b p e (vs.flatMap (parts t h)) fs hon ok, .nop)
  | .absorb a b u true => (.absorb a b (2 * u) true, void) | .offer v l => (.offer (2 * v) l, void)
  | e => (e, .nop)
variable {t}
def phiL (h : Nat → Nat) (t : AllowedLeakage.Tab) : List Ev → List Ev
  | [] => [] | e :: r => let y := phiE t h e; y.1 :: y.2 :: phiL h (lowerEv onCoreOrd (lowerEv onCoreOrd t y.1) y.2) r
variable (g : CoreLeakView.Dial) (dc : Decl)
def phi (x : List Ev) : List Ev := let s := CoreLeakView.run g x; phiL (fun v => (((CoreLeakView.ents s v).head?.map (·.1.e)).getD 0) % 2) { d := dc } x
/-- L0 of the rewritten run -/
def leakY : Leak := fun C x => leakBaseD dc C (phi g dc x)
def pairs {α} : List α → List (α × α) | a :: b :: l => (a, b) :: pairs l | _ => []
def hidE : Ev → Bool | .prove .. | .agg .. | .absorb _ _ _ true | .nop | .send _ [] => true | _ => false
def blank : Ev → Ev | .block b p e _ f h ok => .block b p e [] f h ok | .send _ l => .send 0 l | .offer _ l => .offer 0 l | e => if hidE e then .nop else e
variable {g dc}
/-- phi adds no seen event: the second of each pair is shown to nobody, the first is the event itself but for numbers of packs -/
theorem phi_blank (x) : All2 (fun y e => blank y.1 = blank e ∧ hidE y.2 = true) (pairs (phi g dc x)) x := by
  unfold phi; dsimp only; generalize ({ d := dc } : AllowedLeakage.Tab) = t; generalize (fun v => _ : Nat → Nat) = h
  have p : ∀ t v s tip j ok op a, hidE (part t v s tip j ok op a) = true ∧ blank (part t v s tip j ok op a) = .nop := fun t v s tip j ok op a => by
    cases op <;> simp only [part] <;> (repeat' split) <;> exact ⟨rfl, rfl⟩
  induction x generalizing t with
  | nil => exact .nil
  | cons e _ i =>
    refine .cons ?_ (i _); unfold phiE; split
    · dsimp only; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨(p ..).2, (p ..).1⟩
    · refine ⟨rfl, ?_⟩; cases (parts t h _)[1]? <;> rfl
    all_goals exact ⟨rfl, rfl⟩
/-- a stamp of the design is mined as at most two -/
theorem parts_two (t h v) : (parts t h v).length ≤ 2 := by
  unfold parts; dsimp only; split; exact Nat.le_succ 1; exact List.length_filter_le ..
/-! Back: from the tally's events to the design's. A p: the closers' anchor on parent p; ε c: the index of block c. -/
variable (A ε : Nat → Nat)
def enc (s : Stamp) : Stamp := { s with forms := s.forms.map fun f => { f with p.ext.till := f.p.ext.till + 2 ^ 32 * ε s.anchor } }
/-- stamps of one index stay apart; a block that holds two indices is one stamp -/
def close (a : Nat) (ss : List Stamp) : List Stamp := let l := ss.map (·.anchor)
  if l.all (ε · = ε (l.headD 0)) then ss.map fun s => { enc ε s with anchor := a } else mrg a (ss.map (enc ε))
def mv : LEv → LEv | .send l s => .send l (enc ε s) | .block b p e ss => .block b p e (close ε (A p) ss) | .both x y => .both (mv x) (mv y) | x => x
/-- for each stamp of the design: the releases of its parts, its anchor -/
def kD : LEv → Doc (List Nat × Nat)
  | .send _ s => .w ([s.rel], s.anchor) | .both x y => .cons (kD x) (kD y)
  | .block _ p _ ss => let l := ss.map (·.anchor); if l.all (ε · = ε (l.headD 0)) then .list (ss.map fun s => .w ([s.rel], A p)) else .list [.w (ss.map (·.rel), A p)]
  | _ => .nil
variable (kf : Form → Nat) (kn : Note → Nat)
def srtS (s : Stamp) : Stamp := { s with forms := s.forms.take 1 ++ s.forms.tail.mergeSort fun a b => kf a ≤ kf b }
/-- the order inside sets -/
def srt : LEv → LEv
  | .send l s => .send l (srtS kf s) | .block b p e ss => .block b p e (ss.map (srtS kf)) | .notes l => .notes (l.mergeSort fun a b => kn a ≤ kn b)
  | .both x y => .both (srt x) (srt y) | x => x
variable {A ε kf kn} {kf' : Form → Nat} {kn' : Note → Nat} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop}
abbrev SR (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (s s' : Stamp) : Prop := DM R (stamp onA true s) (stamp onA true s')
theorem PairedBags.pm {α β} {S : α → β → Prop} {l m l' m'} (h : Bag2 S l m) (p : l'.Perm l) (q : m'.Perm m) : Bag2 S l' m' := by
  obtain ⟨k, u, v⟩ := h
  suffices ∃ j, j.Perm k ∧ All2 S l' j from let ⟨j, a, b⟩ := this; ⟨j, a.trans (u.trans q.symm), b⟩
  clear u; induction p generalizing k with
  | nil => exact ⟨_, .refl _, v⟩
  | cons _ _ i => cases v with | cons a b => exact let ⟨_, c, d⟩ := i _ b; ⟨_, c.cons _, .cons a d⟩
  | swap => cases v with | cons a b => cases b with | cons b c => exact ⟨_, .swap .., .cons b (.cons a c)⟩
  | trans _ _ i j => exact let ⟨_, c, d⟩ := j _ v; let ⟨_, e, f⟩ := i _ d; ⟨_, e.trans c, f⟩
theorem enc_dm {s s'} (h : SR R s s') : SR R (enc ε s) (enc ε s') := by
  have f : ∀ {f f'} k, FR R f f' → FR R { f with p.ext.till := f.p.ext.till + k } { f' with p.ext.till := f'.p.ext.till + k } := fun k h => by
    have e := form_till std_anc h
    cases h with | cons a h => cases h with | cons b h => cases h with | cons c h => cases h with | cons d h =>
    exact .cons a (.cons b (.cons c (.cons (.cons (dm_cons.1 d).1 (.cons (dm_n.2 (by dsimp only; rw [e])) .nil)) h)))
  obtain ⟨a, b, c, d, e⟩ := stamp_iff.1 h
  refine stamp_iff.2 ⟨a, b, by simp only [enc, List.all_map]; exact c, d, ?_⟩
  simp only [enc, a]; revert e; cases s.forms <;> cases s'.forms <;> try exact id
  exact fun ⟨p, k, u, v⟩ => ⟨f _ p, _, u.map _, MoveVerdicts.map (MoveVerdicts.imp v fun _ _ _ _ => f _)⟩
theorem srt_dm {s s'} (h : SR R s s') : SR R (srtS kf s) (srtS kf' s') := by
  obtain ⟨a, b, c, d, e⟩ := stamp_iff.1 h
  have p : ∀ (k) (s : Stamp), (srtS k s).forms.all (·.coin) = s.forms.all (·.coin) := fun k s => by
    unfold srtS; cases s.forms; simp; exact ((List.mergeSort_perm ..).cons _).all_eq
  refine stamp_iff.2 ⟨a, b, by rw [p, p, c], d, ?_⟩
  unfold srtS; revert e; cases s.forms <;> cases s'.forms <;> try exact False.elim
  · simp
  · exact fun ⟨p, q⟩ => ⟨p, PairedBags.pm q (List.mergeSort_perm ..) (List.mergeSort_perm ..)⟩
theorem close_dm {a l l'} (q : All2 (SR R) l l') : All2 (SR R) (close ε a l) (close ε a l') := by
  have k : ∀ {l l' : List Stamp}, All2 (SR R) l l' → (l.flatMap (·.forms)).all (·.coin) = (l'.flatMap (·.forms)).all (·.coin) ∧ HB R (l.flatMap (·.forms)) (l'.flatMap (·.forms)) := fun q => by
    induction q with
    | nil => exact ⟨rfl, trivial⟩
    | cons p _ i => have p := stamp_iff.1 p; exact ⟨by simp only [List.flatMap_cons, List.all_append, p.2.2.1, i.1], i.2.app p.2.2.2.2⟩
  unfold close; rw [MoveVerdicts.map_eq.1 (MoveVerdicts.imp q fun _ _ _ _ p => (stamp_iff.1 p).1)]; dsimp only; split
  · exact MoveVerdicts.map (MoveVerdicts.imp q fun _ _ _ _ p => stamp_iff.2 ⟨rfl, (stamp_iff.1 (enc_dm p)).2⟩)
  · have q : All2 (SR R) (l.map (enc ε)) (l'.map (enc ε)) := MoveVerdicts.map (MoveVerdicts.imp q fun _ _ _ _ => enc_dm)
    have z := k q; generalize l.map _ = l at q z; generalize l'.map (enc ε) = m at q z
    cases q with
    | nil => exact .nil
    | cons p q => exact .cons (stamp_iff.2 ⟨rfl, (stamp_iff.1 (low_dm q p)).2.1, z.1, (stamp_iff.1 p).2.2.2.1, z.2⟩) .nil
theorem mv_ev : ∀ {x y}, DM R (ev onA C x) (ev onA C y) → DM R (ev onA C (srt kf kn (mv A ε x))) (ev onA C (srt kf' kn' (mv A ε y))) := by
  have S : Std onA := std_anc
  have nt : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {l y}, leaf y → DM R (ev onA C (.notes l)) (ev onA C y) → ∃ m, y = .notes m := fun {R l y} n h => by kind y n h; exact ⟨_, rfl⟩
  intro x; induction x with
  | both _ _ p q =>
    intro y h; cases y with
    | both => exact .cons (p (dm_cons.1 h).1) (q (dm_cons.1 h).2)
    | _ => exact absurd h.symm (leaf_both trivial)
  | send => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, e, q⟩ := cov_send S (by trivial) h
           cases e <;> exact .cons (.n _) (.cons (dm_cons.1 (dm_cons.1 h).2).1 (.cons (srt_dm (enc_dm q)) .nil))
  | block => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ =>
      obtain ⟨_, _, _, _, e, p, q⟩ := cov_block S (by trivial) h
      cases e <;> cases p rfl <;> exact .cons (.n _) (.cons (.n _) (.cons (dm_of_all2 (MoveVerdicts.map (MoveVerdicts.map (MoveVerdicts.imp (close_dm q) fun _ _ _ _ => srt_dm)))) .nil))
  | notes => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, e⟩ := nt (by trivial) h
           cases e <;> exact .cons (.n _) (.cons (dm_of_bag2 (PairedBags.pm (dm_bag2 (dm_cons.1 (dm_cons.1 h).2).1) (List.mergeSort_perm ..) (List.mergeSort_perm ..))) .nil)
  | _ => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | send => obtain ⟨_, _, e, _⟩ := cov_send S (by trivial) h.symm; cases e
    | block => obtain ⟨_, _, _, _, e, _⟩ := cov_block S (by trivial) h.symm; cases e
    | notes => obtain ⟨_, e⟩ := nt (by trivial) h.symm; cases e
    | _ => exact h
theorem kd_ev : ∀ {x y}, DM R (ev onA C x) (ev onA C y) → DM (fun k k' => All2 (fun v v' => R (0, .rel v) (0, .rel v')) k.1 k'.1 ∧ k.2 = k'.2) (kD A ε x) (kD A ε y) := by
  have S : Std onA := std_anc
  intro x; induction x with
  | both _ _ p q =>
    intro y h; cases y with
    | both => exact .cons (p (dm_cons.1 h).1) (q (dm_cons.1 h).2)
    | _ => exact absurd h.symm (leaf_both trivial)
  | send => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, e, q⟩ := cov_send S (by trivial) h
           cases e <;> exact .w ⟨.cons (stamp_iff.1 q).2.1 .nil, (stamp_iff.1 q).1⟩
  | block => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ =>
      obtain ⟨_, _, _, _, e, p, q⟩ := cov_block S (by trivial) h
      cases e <;> cases p rfl
      all_goals
        simp only [kD, MoveVerdicts.map_eq.1 (MoveVerdicts.imp q fun _ _ _ _ p => (stamp_iff.1 p).1)]; split
        · exact dm_of_all2 (MoveVerdicts.map (MoveVerdicts.imp q fun _ _ _ _ p => .w ⟨.cons (stamp_iff.1 p).2.1 .nil, rfl⟩))
        · exact .cons (.w ⟨MoveVerdicts.map (MoveVerdicts.imp q fun _ _ _ _ p => (stamp_iff.1 p).2.1), rfl⟩) .nil
  | _ => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | send => obtain ⟨_, _, e, _⟩ := cov_send S (by trivial) h.symm; cases e
    | block => obtain ⟨_, _, _, _, e, _⟩ := cov_block S (by trivial) h.symm; cases e
    | _ => exact .nil
def zipD {α β} : Doc α → Doc β → Option (List (α × β))
  | .w a, .w b => some [(a, b)] | .nil, .nil => some [] | .cons a b, .cons c d => (zipD a c).bind fun l => (zipD b d).map (l ++ ·) | _, _ => none
theorem zip_dm {α β} : ∀ {a : Doc α} {b : Doc β} {l}, zipD a b = some l → DM (fun x y => (x, y) ∈ l) a b
  | .w _, .w _, _, rfl => .w (.head _) | .nil, .nil, _, _ => .nil
  | .cons .., .cons .., _, h => by
    obtain ⟨_, p, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .cons ((zip_dm p).mono fun _ _ _ _ => List.mem_append_left _) ((zip_dm q).mono fun _ _ _ _ => List.mem_append_right _)
theorem all2_pairs {α β} {S : α → β → Prop} : ∀ {l m}, All2 S l m → All2 (fun a b => S a.1 b.1) (pairs l) (pairs m)
  | _, _, .nil | _, _, .cons _ .nil => .nil | _, _, .cons a (.cons _ h) => .cons a (all2_pairs h)
/-- other events, alike place by place, with the same recomputable words -/
theorem dl_to {T T' V V'} (d : DL onA C T T' R π) (h : DM R (body onA C V) (body onA C V')) (k : ∀ e, e ∈ kno onA C V ↔ e ∈ kno onA C T)
    (k' : ∀ e, e ∈ kno onA C V' ↔ e ∈ kno onA C T') : ∃ R π, DL onA C V V' R π := by
  have kw : ∀ {T e w}, e ∈ kno onA C T → w ∈ e.words → w ∈ (all onA C T).words := fun m h => List.mem_append_right _ (mem_words_list.2 ⟨_, m, h⟩)
  refine ⟨fun x y => R x y ∧ x ∈ (all onA C V).words ∧ y ∈ (all onA C V').words,
    fun a b => π a b ∧ (∃ z, (z, a) ∈ (all onA C V).words) ∧ ∃ z, (z, b) ∈ (all onA C V').words,
    fun _ _ _ _ p q => d.B _ _ _ _ p.1 q.1, h.mono fun x u y v r => ⟨⟨r, List.mem_append_left _ u, List.mem_append_left _ v⟩,
      List.mem_eraseDups.2 (List.mem_map_of_mem u), List.mem_eraseDups.2 (List.mem_map_of_mem v)⟩, ⟨fun x m => ?_, fun x m => ?_⟩,
    fun x y r p q => ⟨d.pi x y r.1 p q, ⟨_, r.2.1⟩, _, r.2.2⟩, fun _ _ p => p.2, fun i j l r => ⟨fun q => (d.c3 i j l r.1).1 q.1, fun q => (d.c3 i j l r.1).2 q.1⟩⟩
  · obtain ⟨y, u, q⟩ := d.k.1 x ((k x).1 m); have u := (k' y).2 u
    exact ⟨y, u, q.mono fun _ s _ t r => ⟨r, kw m s, kw u t⟩⟩
  · obtain ⟨y, u, q⟩ := d.k.2 x ((k' x).1 m); have u := (k y).2 u
    exact ⟨y, u, q.mono fun _ s _ t r => ⟨r, kw u t, kw m s⟩⟩
end LedgerRules.Priv.TallyMatch.IndexedForms
