import MoulinBinary.OutBoth
import MoulinBinary.BatchCoordStmt
/-! Calls of the coordinator and commands of the game, on machines and on the program. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
variable {ι ι' ε α : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {O : Oracle} {J : BatchCoord} {x : Runner} {w : World Store}

def Roomy (s : Stage Unit) : Prop := Upto (2 ^ 32) s.phaseCoord.1 ∧ Upto (2 ^ 32) s.phaseCoord.2
/-- T' ends in a stage that keeps the flag f; under p it is short, and T ends alike unless it is flagged. -/
def Tracks (O : Oracle) (f : Bool) (p : Prop) (T T' : Orc α) (π : α → Stage Unit) : Prop :=
  ∃ v, Gives O T' v ∧ (f = true → (π v).flag = true) ∧ (p → Roomy (π v) ∧ ((π v).flag = true ∨ Gives O T v))
theorem run_tracks (O : Oracle) (x : Runner) (s : Stage Unit) (p : Lang.Proc) (a b c d : Bytes) : Tracks O s.flag (Mimic O x p ∧ Roomy s ∧
    Upto (2 ^ 32) a ∧ Upto (2 ^ 32) b ∧ Upto (2 ^ 32) c ∧ Upto (2 ^ 32) d) (s.run p a b c d x) (s.run p a b c d) (·.2) := by
  refine ⟨_, (events_gives O p _).map _, fun f => by simp only [f, Bool.true_or], fun ⟨hp, hs, ha, hb, hc, hd⟩ => ?_⟩
  have m1 := (Tidy.marks hp.1 (O := O) (e := .make) ⟨by decide, Nat.le_refl _, by decide⟩ hs.1 hs.2 ha hb hc hd).1
  have e := marks_opened O p s.phaseCoord.1 s.phaseCoord.2 a b c d
  unfold marks at e
  refine ⟨kept_upto hs fun z m => m1 z (List.mem_filter.1 (show _ ∈ noLeak _ from e ▸ List.mem_filter.2 ⟨m, rfl⟩)).1,
    (hp.2 s.phaseCoord a b c d (six_upto (Nat.le_refl _) hs ha hb hc hd)).imp (fun f => by simp only [decide_eq_true f, Bool.or_true]) fun ⟨u, g, e1, e2, e3⟩ => ?_⟩
  have := g.map fun l => (heard l, ({ s with phaseCoord := (stored l).getD s.phaseCoord, flag := s.flag || decide (wrong l) } : Stage Unit))
  rwa [e1, e2, e3] at this
theorem look_tracks (O : Oracle) (x : Runner) (s : Stage Unit) (p : Lang.Proc) (a b c d : Bytes) : ∃ v, Gives O (s.look p a b c d) v ∧
    (s.flag = true → v.2 = true) ∧ (Mimic O x p → Roomy s → Upto (2 ^ 32) a → Upto (2 ^ 32) b → Upto (2 ^ 32) c → Upto (2 ^ 32) d →
      v.2 = true ∨ Gives O (s.look p a b c d x) v) :=
  let ⟨_, g, f, t⟩ := run_tracks O x s p a b c d
  ⟨_, g.map _, fun e => by simp only [f e, Bool.true_or], fun h1 h2 h3 h4 h5 h6 =>
    (t ⟨h1, h2, h3, h4, h5, h6⟩).2.imp (fun e => by simp only [e, Bool.true_or]) (·.map _)⟩
theorem fold_tracks {β : Type} {F F' : α → β → Orc α} {π : α → Stage Unit} {q : α → Prop} {p : β → Prop}
    (h : ∀ s b, ∃ v, Gives O (F' s b) v ∧ ((π s).flag = true → (π v).flag = true) ∧ (q s → p b → q v ∧ ((π v).flag = true ∨ Gives O (F s b) v))) :
    ∀ (l : List β) s, ∃ v, Gives O (l.foldlM F' s) v ∧ ((π s).flag = true → (π v).flag = true) ∧
      (q s → (∀ b ∈ l, p b) → q v ∧ ((π v).flag = true ∨ Gives O (l.foldlM F s) v))
  | [], s => ⟨s, rfl, id, fun a _ => ⟨a, .inr rfl⟩⟩
  | b :: l, s =>
    let ⟨u, g, f, t⟩ := h s b
    let ⟨v, g', f', t'⟩ := fold_tracks h l u
    ⟨v, g.bind g', fun e => f' (f e), fun a c =>
      have k := t a (c b List.mem_cons_self); have k' := t' k.1 fun y m => c y (List.mem_cons_of_mem _ m)
      ⟨k'.1, k.2.elim (fun e => .inl (f' e)) fun e => k'.2.imp_right e.bind⟩⟩
theorem tab_upto {n k : Nat} (h : n ≤ k) {f : Nat → Nat} (hf : ∀ t, f t < 256) : Upto k (E2E.tab n f) :=
  ⟨by rw [E2E.PB.Alg.tab_len]; exact h, fun y m => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 m; exact hf t⟩
theorem notes_track (O : Oracle) (x : Runner) (J : BatchCoord) {s : Stage Unit} (hs : Roomy s) {j : Bytes} (hj : Upto (2 ^ 32) j) (a b : Bytes) (l : List Bytes) :
    let T := fun y : Runner => (s.run J.open a b [] [] y).bind fun s =>
      (l.foldlM (fun s x => (Stage.run s J.note x [] [] [] y).map (·.2)) s.2).map fun s => ({ s with phaseCoord := (s.phaseCoord.1, j) } : Stage Unit)
    Tracks O false (Mimic O x J.open ∧ Mimic O x J.note ∧ Upto (2 ^ 32) a ∧ Upto (2 ^ 32) b ∧ ∀ y ∈ l, Upto (2 ^ 32) y) (T x) (T Lang.Proc.events) id := by
  obtain ⟨u, g, -, t⟩ := run_tracks O x s J.open a b [] []
  obtain ⟨v, g', f', t'⟩ := fold_tracks (O := O) (π := id) (q := Roomy) (p := fun y => Mimic O x J.note ∧ Upto (2 ^ 32) y)
    (F := fun s y => (Stage.run s J.note y [] [] [] x).map (·.2)) (F' := fun s y => (Stage.run s J.note y []).map (·.2)) (fun s y =>
      let ⟨_, g, f, t⟩ := run_tracks O x s J.note y [] [] []
      ⟨_, g.map _, f, fun a b => (t ⟨b.1, a, b.2, .nil, .nil, .nil⟩).imp_right (·.imp_right (·.map _))⟩) l u.2
  refine ⟨_, g.bind (g'.map _), nofun, fun ⟨a, b, c, d, e⟩ => ?_⟩
  have k := t ⟨a, hs, c, d, .nil, .nil⟩
  have k' := t' k.1 fun y m => ⟨b, e y m⟩
  exact ⟨⟨k'.1.1, hj⟩, k.2.elim (fun e => .inl (f' e)) fun e => k'.2.imp_right fun z => e.bind (z.map _)⟩
theorem blank_roomy {a : Nat} {b : Bytes} (ha : a ≤ 2 ^ 32) (hb : Upto (2 ^ 32) b) : Roomy (blank a b) := ⟨.zeros ha, hb⟩
theorem ledger_tracks (O : Oracle) (x : Runner) (J : BatchCoord) (r : Record) : Tracks O false (Mimic O x J.open ∧ Mimic O x J.note ∧
    Upto (2 ^ 32) r.task ∧ Upto (2 ^ 32) r.file ∧ ∀ y ∈ r.xs.take 20, Upto (2 ^ 32) y) (r.ledger J x) (r.ledger J) id := by
  unfold Record.ledger
  exact notes_track O x J (blank_roomy (by decide) .nil) (tab_upto (by decide) fun t => (r.junk t).isLt) ..
theorem sub_upto {k : Nat} {a b : Bytes} (h : Upto k a) (s : b.Sublist a) : Upto k b := ⟨Nat.le_trans s.length_le h.1, fun y m => h.2 y (s.subset m)⟩
theorem getD_upto {k n : Nat} {l : List Bytes} (h : ∀ a ∈ l, Upto k a) : Upto k (l.getD n []) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[n]? with
  | none => exact .nil
  | some a => exact h a (List.mem_of_getElem? e)
theorem nat_upto {k n : Nat} {l : List Octets} (h : ∀ a ∈ l, a.length ≤ k) : Upto k (l.getD n []).nat := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[n]? with
  | none => exact .nil
  | some a => exact .nat (h a (List.mem_of_getElem? e))
theorem same_tracks (O : Oracle) (x : Runner) (J : BatchCoord) (W : Num → Com) (l : Line) (s : Stage Unit) (n : Nat) (a : Bytes) :
    Tracks O s.flag (Mimic O x J.same ∧ Roomy s ∧ (∀ y ∈ l.sums, y.length ≤ 2 ^ 31) ∧ Upto (2 ^ 32) a) (l.same J W s n a x) (l.same J W s n a) (·.2) := by
  have h := Lang.hash_gives O .shake256 (l.core W n a) 64
  obtain ⟨v, g, f, t⟩ := run_tracks O x s J.same (l.sums.getD n []).nat ((l.core W n a).take 64) (stream O .shake256 (l.core W n a) 64) []
  refine ⟨v, h.bind g, f, fun ⟨b, c, d, e⟩ => (t ⟨b, c, (nat_upto d).mono (by decide), sub_upto e ((List.take_sublist ..).trans ?_),
    ⟨by rw [length_stream]; decide, stream_lt _ _ _ _⟩, .nil⟩).imp_right (·.imp_right h.bind)⟩
  unfold Line.core
  split
  · exact List.take_sublist ..
  · exact (List.drop_sublist ..).trans (List.take_sublist ..)

def reply (a : Ans) : Bytes := match a with | .seen e => heard e | _ => []
theorem reply_see (t : Events) : reply (.seen (t.map (see (prog code)))) = heard t := by
  simp only [reply, heard, replies_see]
  cases replies t <;> rfl
/-- T' keeps the flag; under p it leaves all short, and T ends alike unless the flag is set. -/
def Keeps (O : Oracle) (w : World Store) (p : Prop) (T T' : Orc (Ans × World Store)) : Prop := ∃ a w', Gives O T' (a, w') ∧ (w.flag = true → w'.flag = true) ∧
  (p → Short w' ∧ Upto (2 ^ 32) (reply a) ∧ (w'.flag = true ∨ ∃ a', Gives O T (a', w') ∧ reply a' = reply a))
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem world_keeps (m : Machine XQ Store) (P : Proc Store) (k : Moulin.Call) (priv : Bytes) (put : Store → Bool → List (Proc Store)) {p : Prop}
    (h : p → (∃ y, m = roving B code y ∧ y.Ok B code) ∧ Short w ∧ k.e ≠ .make ∧ (Upto (2 ^ 31) P.store.1 ∧ Upto (2 ^ 31) P.store.2) ∧
      Upto (2 ^ 31) k.inp ∧ Upto (2 ^ 32) k.msg ∧ Upto (2 ^ 32) priv ∧ Upto (2 ^ 31) k.coins ∧
      ∀ (s : Store) a, Upto (2 ^ 31) s.1 ∧ Upto (2 ^ 31) s.2 → ∀ x ∈ put s a, Upto (2 ^ 31) x.store.1 ∧ Upto (2 ^ 31) x.store.2) :
    Keeps O w p (w.run m P k priv put) (w.run (prog code) P k priv put) := by
  have g : Gives O ((prog code).exec k.e P.store ⟨k.inp, k.msg, priv, k.coins⟩)
    (trace O (opened (code k.e)) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins]) := events_gives ..
  refine ⟨_, _, g.map _, fun f => by simp only [f, Bool.true_or], fun z => ?_⟩
  obtain ⟨⟨y, rfl, hH⟩, hw, hm, s1, s3, s4, s5, s6, hp⟩ := h z
  obtain ⟨m1, m2⟩ := hT.marks (O := O) (e := k.e) (by omega) s1.1 s1.2 s3 s4 s5 s6
  have hc := holds_call (hB _) (hH k.e [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins]) O k.e
    (six_upto (Nat.le_refl _) ⟨s1.1.mono (by decide), s1.2.mono (by decide)⟩ (s3.mono (by decide)) s4 s5
    (s6.mono (by decide))) fun c => absurd c hm
  generalize trace O (opened (code k.e)) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins] = t at *
  refine ⟨⟨hw.ek, hw.secret, fun x hx => ?_, hp _ _ (kept_upto s1 m1)⟩, by rw [reply_see]; exact heard_upto fun o m => (m2 o m).1, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      have := m2 o (List.mem_filter.1 ho).1
      exact ⟨⟨List.length_take_le .., fun v hv => this.1.2 v (List.mem_of_mem_take hv)⟩, this.2⟩
    · exact hw.files x hx
  by_cases hn : Ev.fault ∈ t
  · exact .inl (by simp only [List.any_eq_true.2 ⟨_, hn, (rfl : (Ev.fault : Ev Store).isFault = true)⟩, Bool.or_true, Bool.true_or])
  obtain ⟨u, g1, -, e⟩ := hc hn
  obtain ⟨a, b, d, f⟩ := same_marks e hn
  have g3 : Gives O ((roving B code y).exec k.e P.store ⟨k.inp, k.msg, priv, k.coins⟩) (settle P.store u) := g1.map _
  refine .inr ⟨.seen ((settle P.store u).map (see (roving B code y))), ?_, by
    rw [show see (roving B code y) = see (prog code) from funext fun v => by cases v <;> rfl, reply_see, reply_see, (same_end e).1]⟩
  rw [← a, ← b, ← d, ← f]
  exact g3.map _
/-- A start or a call, with short strings if p holds. -/
def Plain (p : Prop) : Cmd XQ → Prop
  | .start _ _ _ a b inp coins => p → a < 2 ^ 31 ∧ b < 2 ^ 31 ∧ inp.length ≤ 2 ^ 31 ∧ coins.length ≤ 2 ^ 31
  | .call _ _ inp msg => p → inp.length ≤ 2 ^ 31 ∧ msg.length ≤ 2 ^ 31
  | _ => False
theorem step_keeps (hW : ∀ d, (W d).Fit) (m : Machine XQ Store) (hb : m.blank = (prog code).blank) {p : Prop}
    (hm : p → ∃ y, m = roving B code y ∧ y.Ok B code) {c : Cmd XQ} (hc : Plain p c) :
    Keeps O w (p ∧ Short w) (step m W w c) (step (prog code) W w c) := by
  have pass : Keeps O w (p ∧ Short w) (.ret (.seen [], w)) (.ret (.seen [], w)) := ⟨_, _, rfl, id, fun z => ⟨z.2, .nil, .inr ⟨_, rfl, rfl⟩⟩⟩
  cases c with
  | start q e other a b inp coins =>
    simp only [step, hb]
    split
    case h_2 => exact pass
    next ek y h1 h2 =>
    split
    case isFalse => exact pass
    next ho =>
    refine world_keeps hB hT _ _ _ _ _ fun ⟨z, hw⟩ => ?_
    obtain ⟨i1, i2, i3⟩ := hw.input hW ho h2
    obtain ⟨c1, c2, c3, c4⟩ := hc z
    exact ⟨hm z, hw, i1, ⟨.zeros (Nat.le_of_lt c1), .zeros (Nat.le_of_lt c2)⟩, .nat c3, ((hw.ek _ _ h1).append i2).mono (by decide),
      ((hw.secret q).append i3).mono (by decide), .nat c4, fun s _ u v k => (List.mem_append.1 k).elim (hw.procs v) fun k => List.mem_singleton.1 k ▸ u⟩
  | call n e inp msg =>
    simp only [step]
    split
    case h_2 => exact pass
    next P h1 =>
    split
    case isFalse => exact pass
    next he =>
    refine world_keeps hB hT _ _ _ _ _ fun ⟨z, hw⟩ => ⟨hm z, hw, fun c => by simp only at c; subst c; simp at he, hw.procs P (List.mem_of_getElem? h1),
      .nat (hc z).1, (Upto.nat (hc z).2).mono (by decide), .nil, .nil, fun s _ u v k => (List.mem_or_eq_of_mem_set k).elim (hw.procs v) fun k => ?_⟩
    rw [k]
    split <;> exact u
  | _ => exact hc.elim
theorem along_keeps (hW : ∀ d, (W d).Fit) (m : Machine XQ Store) (hb : m.blank = (prog code).blank) {p : Prop}
    (hm : p → ∃ y, m = roving B code y ∧ y.Ok B code) (w : World Store) {cs : List (Cmd XQ)} (hc : ∀ c ∈ cs, Plain p c) :
    ∃ as w', Gives O (along (fun e => opened (code e)) W w cs) (as, w') ∧ (w.flag = true → w'.flag = true) ∧ as.length = cs.length ∧
      (p → Short w → Short w' ∧ (∀ a ∈ as, Upto (2 ^ 32) a) ∧ (w'.flag = true ∨ Gives O (along code W w cs m) (as, w'))) := by
  have k : ∀ (cs : List (Cmd XQ)) (y : List Bytes × World Store), (∀ c ∈ cs, Plain p c) → ∃ v, Gives O (cs.foldlM (fun x c =>
      (step (prog code) W x.2 c).map fun r => (x.1 ++ [reply r.1], r.2)) y) v ∧ (y.2.flag = true → v.2.flag = true) ∧
      v.1.length = y.1.length + cs.length ∧ (p → Short y.2 → (∀ a ∈ y.1, Upto (2 ^ 32) a) → Short v.2 ∧ (∀ a ∈ v.1, Upto (2 ^ 32) a) ∧
        (v.2.flag = true ∨ Gives O (cs.foldlM (fun x c => (step m W x.2 c).map fun r => (x.1 ++ [reply r.1], r.2)) y) v)) := fun cs => by
    induction cs with
    | nil => exact fun y _ => ⟨y, rfl, id, rfl, fun _ a b => ⟨a, b, .inr rfl⟩⟩
    | cons c cs ih =>
      intro y hc
      obtain ⟨a, w', g, f, t⟩ := step_keeps (O := O) (w := y.2) hB hT hW m hb hm (hc c List.mem_cons_self)
      obtain ⟨v, g', f', n, t'⟩ := ih (y.1 ++ [reply a], w') fun c h => hc c (List.mem_cons_of_mem _ h)
      refine ⟨v, (g.map _).bind g', fun e => f' (f e), by rw [n, List.length_append, List.length_cons, List.length_cons, List.length_nil]; omega, fun z s u => ?_⟩
      obtain ⟨t1, t2, t3⟩ := t ⟨z, s⟩
      obtain ⟨u1, u2, u3⟩ := t' z t1 fun b h => (List.mem_append.1 h).elim (u b) fun h => List.mem_singleton.1 h ▸ t2
      exact ⟨u1, u2, t3.elim (fun e => .inl (f' e)) fun ⟨a', e1, e2⟩ => u3.imp_right fun e => (e1.map _).bind (e2 ▸ e)⟩
  obtain ⟨v, g, f, n, t⟩ := k cs ([], w) hc
  exact ⟨v.1, v.2, g, f, n.trans (Nat.zero_add _), fun z s => t z s nofun⟩
end Threshold.Moulin.Out
