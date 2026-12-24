import Lang.LinkHash
import Lang.Erase
/-! The linked program behaves as the program over the oracle Keccak, up to a public map on the leakage. -/
namespace Threshold.Lang
open Kp
variable {O : Oracle}

abbrev Run := OptionT (StateM Events)

theorem bind_run {α β : Type} (x : Run α) (f : α → Run β) (tr : Events) : (x >>= f).run.run tr =
    match x.run.run tr with
    | (some a, t) => (f a).run.run t
    | (none, t) => (none, t) := by
  show (fun r : Option α × Events => ((match r.1 with | some a => f a | none => Pure.pure none : StateM Events (Option β))).run r.2)
    (x.run.run tr) = _
  rcases x.run.run tr with ⟨_ | a, t⟩ <;> rfl

/-- Every value of x is in P. -/
def Yields {α : Type} (x : Run α) (P : α → Prop) : Prop := ∀ tr a t, x.run.run tr = (some a, t) → P a

theorem Yields.bind {α β : Type} {x : Run α} {f : α → Run β} {R : α → Prop} {P : β → Prop} (h : Yields x R)
    (hf : ∀ a, R a → Yields (f a) P) : Yields (x >>= f) P := fun tr b t e => by
  rw [bind_run] at e
  rcases hx : x.run.run tr with ⟨_ | a, u⟩ <;> rw [hx] at e
  · cases e
  · exact hf a (h _ _ _ hx) _ _ _ e
theorem Yields.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Yields (pure a) P := fun _ _ _ e => by cases e; exact h
theorem Yields.any {α : Type} (x : Run α) : Yields x fun _ => True := fun _ _ _ _ => trivial
theorem Yields.congr {α β : Type} {x : Run α} {f g : α → Run β} {P : α → Prop} (h : Yields x P) (e : ∀ a, P a → f a = g a) :
    x >>= f = x >>= g := by
  funext tr
  show (x >>= f).run.run tr = (x >>= g).run.run tr
  rw [bind_run, bind_run]
  rcases hx : x.run.run tr with ⟨_ | a, u⟩
  · rfl
  · show (f a).run.run u = (g a).run.run u
    rw [e a (h _ _ _ hx)]

theorem yields_check (b : Bool) : Yields (check keepAll b) fun _ => b = true := by
  cases b
  · intro _ _ _ e; cases e
  · exact .pure rfl
theorem yields_shown (s : St) (e : Expr) : Yields (shown keepAll s e) fun v => e.eval s = some v := by
  refine Yields.bind (R := fun v => e.eval s = some v) ((Yields.any _).bind fun _ _ => ?_) fun v h => (Yields.any _).bind fun _ _ => .pure h
  cases e.eval s
  · intro _ _ _ e; cases e
  · exact .pure rfl
theorem yields_region (s : St) (x : Slice) :
    Yields (region keepAll s x) fun r => (s.read r).size = r.len ∧ x.len.eval s = some r.len :=
  (Yields.any _).bind fun _ _ => (yields_shown s _).bind fun _ h => (yields_check _).bind fun _ h' =>
    .pure ⟨size_slice (of_decide_eq_true h'), h⟩
theorem yields_regions (s : St) : ∀ xs : List Slice,
    Yields (xs.mapM (region keepAll s)) fun rs => rs.length = xs.length ∧ ∀ r ∈ rs, (s.read r).size = r.len
  | [] => .pure ⟨rfl, nofun⟩
  | x :: xs => by
    rw [List.mapM_cons]
    exact (yields_region s x).bind fun r hr => (yields_regions s xs).bind fun rs hrs =>
      .pure ⟨congrArg (· + 1) hrs.1, List.forall_mem_cons.2 ⟨hr.1, hrs.2⟩⟩

theorem hasher_fits (d : Dom) (k : Nat) (l : List Nat) (h : l.length = k + 1) : (hasher d k).head.fits 0 l = true := by
  simp only [Head.fits, hasher, h, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨rfl, by simp⟩, fun x hx => ?_⟩
  have := (List.of_mem_zip hx).1
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at this
  rcases x with ⟨p, n⟩
  rcases this with ⟨_, _, rfl⟩ | rfl <;> rfl

/-- The run of the sponge: its result, and no event but leakage. -/
theorem hasher_full (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    ∃ t, (full O (hasher d bs.length).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).1 = some t ∧
      t.arr bs.length = (stream keccakOracle d (bs.flatMap (·.toList)) y.size).toArray ∧
      noLeak (full O (hasher d bs.length).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 = [] := by
  have h := hasher_wp (O := O) (tr := []) d bs y hy
  have e : St.of [0] (bs ++ [y, zeros 25]) = (hasher d bs.length).head.frame [] (bs ++ [y]) := by
    simp [St.of, Head.frame, hasher]
  unfold wp at h
  rw [e, show ([] : Events) = noLeak [] from rfl, den_eq_full] at h
  rcases hx : full O (hasher d bs.length).body ((hasher d bs.length).head.frame [] (bs ++ [y])) [] with ⟨_ | t, u⟩ <;> rw [hx] at h
  · exact h.elim
  · exact ⟨t, rfl, by rw [← h.2]; simp [St.arr], h.1⟩

def seen : Ev Store → Ev Bytes
  | .leak l => .leak l | .hash d l n => .hash d l n | .reveal l => .reveal l | .commit s => .commit s.1
  | .reply a b => .reply a b | .fault => .fault
theorem seen_keeps : Keeps seen := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
def unseen : Ev Bytes → Ev Store | .leak l => .leak l | .hash d l n => .hash d l n | _ => .fault
theorem unseen_seen {t : Events} (h : noLeak t = []) : (t.map seen).map unseen = t := by
  rw [List.map_map]
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  have := List.filter_eq_nil_iff.1 h e he
  cases e <;> first | rfl | exact absurd rfl this
theorem no_fault {t : Events} (h : noLeak t = []) : Ev.fault ∉ t := fun hf => List.filter_eq_nil_iff.1 h _ hf rfl

theorem hasher_trace (d : Dom) (bs : List Vec) (y : Vec) :
    trace O (hasher d bs.length) ((bs ++ [y]).map (·.toList)) =
      (full O (hasher d bs.length).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 := by
  rw [trace_of_fits _ _ _ (hasher_fits _ _ _ (by simp))]
  simp [Function.comp_def]

theorem trace_plain (O O' : Oracle) {p : Proc} (h : p.body.plain = true) (ins : List Bytes) : trace O p ins = trace O' p ins := by
  simp only [trace, Proc.run, exec_plain (askO O) (askO O') keepAll p.body h]

theorem same_leaks {p : Proc} (hp : p.checked = true) {ins ins' : List Bytes} (ha : ∀ a, a < ins.length → (p.head.env true).arr a = true)
    (hl : ins.map (·.length) = ins'.map (·.length)) (n1 : noLeak (trace O p ins) = []) (n2 : noLeak (trace O p ins') = []) :
    trace O p ins = trace O p ins' := by
  have hl' : ins.length = ins'.length := by simpa using congrArg List.length hl
  have f1 := erase_follows hp O (ins := ins) (ins' := ins') ⟨hl, fun a h => by
    have : ins.length ≤ a := Nat.le_of_not_lt fun lt => by rw [ha a lt] at h; cases h
    rw [List.getElem?_eq_none this, List.getElem?_eq_none (hl' ▸ this)]⟩ seen_keeps (no_fault n1)
  have f2 := erase_follows hp O (ins := ins') ⟨rfl, fun _ _ => rfl⟩ seen_keeps (no_fault n2)
  unfold Sim.Follows at f1 f2
  rw [marks_map seen_keeps (no_fault n1), n1] at f1
  rw [marks_map seen_keeps (no_fault n2), n2] at f2
  rw [← unseen_seen n1, ← unseen_seen n2, ← f1, ← f2]

theorem only_leaks {t : Events} (h : noLeak t = []) : (t ++ [Ev.leak []]).filter (·.isLeak) = t ++ [.leak []] :=
  List.filter_eq_self.2 fun e he => by
    rcases List.mem_append.1 he with he | he
    · simpa using List.filter_eq_nil_iff.1 h e he
    · cases List.mem_singleton.1 he; rfl

/-- The leakage of the sponge depends on the lengths only. -/
theorem hasher_leaks (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    (full O (hasher d bs.length).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 ++ [.leak []] =
      hashLeaks d (bs.map (·.size)) y.size := by
  obtain ⟨_, _, _, n1⟩ := hasher_full (O := O) d bs y hy
  obtain ⟨_, _, _, n2⟩ := hasher_full (O := O) d (bs.map fun b => zeros b.size) (zeros y.size) (by rw [size_zeros]; exact hy)
  rw [← hasher_trace] at n1 n2
  rw [List.length_map] at n2
  rw [← hasher_trace, ← only_leaks n1, same_leaks (hasher_checked ..) (fun a h => hasher_arr _ _ a (by simp at h; omega)) (by simp [Function.comp_def]) n1 n2,
    trace_plain O keccakOracle (hasher_plain ..), hashLeaks, List.length_map]
  have : List.map (·.toList) ((bs.map fun b => zeros b.size) ++ [zeros y.size]) =
      (bs.map (·.size) ++ [y.size]).map (List.replicate · 0) := by simp [zeros, Function.comp_def]
  rw [this]

theorem back_skip (t : St) (ps : List Arr) (rs : List Region) (p : Arr) (r : Region) (j : Nat) (s : St) (hp : p.out = true)
    (h : ∀ q ∈ ps, q.out = false) (hl : rs.length = ps.length) :
    back t j (ps ++ [p]) (rs ++ [r]) s = s.write r (t.arr (j + ps.length)) := by
  induction ps generalizing rs j with
  | nil => cases rs with
    | nil => simp [back, hp]
    | cons => cases hl
  | cons q ps ih => cases rs with
    | nil => cases hl
    | cons r' rs =>
      simp only [List.cons_append, back, h q (List.mem_cons_self ..), Bool.false_eq_true, if_false]
      rw [ih rs (j + 1) (fun q hq => h q (List.mem_cons_of_mem _ hq)) (Nat.succ.inj hl), List.length_cons]
      congr 2; omega

/-- The sink that puts the leakage of the sponge in the place of a call. -/
def keepExpanded : Ev Store → StateM Events Unit
  | .hash d l n => modify (· ++ hashLeaks d l n)
  | e => keepAll e

theorem link_xof (d : Dom) (dst : Slice) (parts : List Slice) (h : (Stmt.xof d dst parts).linkable = true) (s : St) :
    exec (askO O) keepAll (Stmt.xof d dst parts).link s = exec (askO keccakOracle) keepExpanded (.xof d dst parts) s := by
  show (parts ++ [dst]).mapM (region keepAll s) >>= _ = parts.mapM (region keepAll s) >>= _
  rw [List.mapM_append, bind_assoc]
  refine (yields_regions s parts).congr fun rs hrs => ?_
  rw [List.mapM_cons, List.mapM_nil, bind_assoc, bind_assoc]
  refine (yields_region s dst).congr fun r hr => ?_
  have hn : (s.read r).size < 2 ^ 64 := by
    obtain ⟨a, off, len⟩ := dst
    cases len <;> simp only [Stmt.linkable, decide_eq_true_eq, Bool.false_eq_true] at h
    cases hr.2; rw [hr.1]; exact h
  have hk : (rs.map s.read).length = parts.length := by rw [List.length_map, hrs.1]
  obtain ⟨t, h1, h2, _⟩ := hasher_full (O := O) d (rs.map s.read) (s.read r) hn
  have h3 := hasher_leaks (O := O) d (rs.map s.read) (s.read r) hn
  have h4 : (rs.map s.read).map (·.size) = rs.map (·.len) := by
    rw [List.map_map]; exact List.map_congr_left hrs.2
  have h5 := back_skip t ((List.range parts.length).map fun j => ⟨"m" ++ toString j, .u8, .any, none, false⟩) rs
    ⟨"out", .u8, .any, none, true⟩ r 0 s rfl (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl) (by simp [hrs.1])
  rw [List.length_map, List.length_range, Nat.zero_add] at h5
  rw [hk] at h1 h2 h3
  rw [h4, hr.1] at h3
  rw [hr.1, List.flatMap_map] at h2
  simp only [pure_bind, bind_assoc, List.reverse_nil, List.length_nil]
  rw [hasher_fits d parts.length _ (by simp [hrs.1]), List.map_append, List.map_singleton]
  generalize (hasher d parts.length).head.frame [] (rs.map s.read ++ [s.read r]) = s0 at h1 h3
  funext tr
  have e1 : (exec (askO O) keepAll (hasher d parts.length).body s0).run.run tr = (some t, tr ++ (full O (hasher d parts.length).body s0 []).2) := by
    rw [← h1]; exact full_append O _ s0 tr
  refine (bind_run (exec (askO O) keepAll (hasher d parts.length).body s0) _ tr).trans ?_
  rw [e1]
  have e2 := xof_askO keccakOracle d (rs.flatMap fun r => (s.read r).toList) r.len (tr ++ hashLeaks d (rs.map (·.len)) r.len)
  show (some (back t 0 (hasher d parts.length).head.params (rs ++ [r]) s), tr ++ _ ++ [Ev.leak []]) =
    (fun x : Bytes × Events => (some (s.write r x.1.toArray), x.2)) ((xof (askO keccakOracle) d _ r.len).run _)
  rw [e2, List.append_assoc, h3]
  show _ = (some (s.write r (List.toArray _)), _)
  rw [← h2, ← h5]; rfl

theorem link_exec (c : Stmt) (h : c.linkable = true) :
    exec (askO O) keepAll c.link = exec (askO keccakOracle) keepExpanded c := by
  induction c with
  | seq a b iha ihb =>
    simp only [Stmt.linkable, Bool.and_eq_true] at h; funext s; simp only [Stmt.link, exec, iha h.1, ihb h.2]
  | ite c a b iha ihb =>
    simp only [Stmt.linkable, Bool.and_eq_true] at h; funext s; simp only [Stmt.link, exec, iha h.1, ihb h.2]; rfl
  | «for» i lo hi b ih => funext s; simp only [Stmt.link, exec, ih h]; rfl
  | call g b res x args arrs ih => funext s; simp only [Stmt.link, exec, ih h]; rfl
  | xof d dst parts => funext s; exact link_xof d dst parts h s
  | _ => rfl

theorem expand_append (a b : Events) : expand (a ++ b) = expand a ++ expand b := List.flatMap_append

def relExpand : MRel (StateM Events) (StateM Events) where
  R x y := ∀ tr, y.run (expand tr) = ((x.run tr).1, expand (x.run tr).2)
  pure _ _ := rfl
  bind := fun {_ _ x y f g} hx hf tr => by
    show (g (y.run (expand tr)).1).run (y.run (expand tr)).2 = _
    rw [hx tr]; exact hf _ _

theorem relExpand_emit (e : Ev Store) : relExpand.R (keepAll e) (keepExpanded e) := fun tr => by
  show (keepExpanded e).run (expand tr) = ((), expand (tr ++ [e]))
  rw [expand_append]
  cases e <;> simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil] <;> rfl

/-- The linked entry asks no oracle. Its events are those of the entry under Keccak, with the leakage of the sponge, which
depends on function and lengths only, in the place of each call. -/
theorem link_trace (O : Oracle) (p : Proc) (h : p.body.linkable = true) (ins : List Bytes) :
    trace O p.link ins = expand (trace keccakOracle p ins) := by
  have e : p.link.run (askO O) keepAll ins = p.run (askO keccakOracle) keepExpanded ins := by
    simp only [Proc.run, Proc.link, link_exec p.body h]; rfl
  have := relExpand.run relExpand_emit (fun q => relExpand.pure (keccakOracle q)) p ins []
  unfold trace
  rw [e]
  exact congrArg Prod.snd this

theorem noLeak_expand (t : Events) : noLeak (expand t) = noLeak t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [← List.singleton_append, expand_append, noLeak_append, noLeak_append, ih]
    congr 1
    cases e <;> simp [expand, noLeak, hashLeaks, Ev.isLeak]

/-- Without leakage, the linked entry has the events of the entry under Keccak. -/
theorem link_marks (O : Oracle) (p : Proc) (h : p.body.linkable = true) (ins : List Bytes) :
    marks O p.link ins = marks keccakOracle p ins := by
  unfold marks; rw [link_trace O p h, noLeak_expand]

end Threshold.Lang
