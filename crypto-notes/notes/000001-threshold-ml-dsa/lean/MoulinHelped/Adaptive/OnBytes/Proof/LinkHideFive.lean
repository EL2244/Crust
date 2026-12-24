import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideEarly
open Common Common.Hop MoulinMajority.Linking.Hide
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {α α' β : Type} {M : ℕ} [NeZero M] {s : HiddenStore G} {K : ℕ × Bytes → Bytes → Prop} {T : Tab LA} {T' : Tab (BA M)}

section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {U : Tab V} {U' : Tab V'}
  {P : α → Tab V → α' → Tab V' → Prop}
omit [NeZero M]
theorem coup_held {p' : Prog Z' V' α'} {z : Z} {v : V z} (h : U z = some v) {k : V z → Prog Z V α}
    (u : Coup ν ν' (k v) U p' U' P) : Coup ν ν' (.ask z k) U p' U' P := fun F F' w => by
  rw [lazyT_ask_some k h]; exact u F F' w
theorem coup_split {z : Z} {z₁ z₂ : Z'} (φ : V' z₁ → V' z₂ → V z) (law : ν z = (ν' z₁).bind fun a => (ν' z₂).map (φ a)) (ne : z₂ ≠ z₁)
    (h : U z = none) (h₁ : U' z₁ = none) (h₂ : U' z₂ = none) {k : V z → Prog Z V α} {k' : V' z₁ → V' z₂ → Prog Z' V' α'}
    (new : ∀ a b, Coup ν ν' (k (φ a b)) (update U z (some (φ a b))) (k' a b) (update (update U' z₁ (some a)) z₂ (some b)) P) :
    Coup ν ν' (.ask z k) U (.ask z₁ fun a => .ask z₂ (k' a)) U' P := fun F F' w => by
  rw [lazyT_ask_none k h, lazyT_ask_none _ h₁, law, PMF.bind_bind]
  refine (avg_bind ..).trans_le ((avg_le_avg fun a _ => ?_).trans_eq (avg_bind ..).symm)
  rw [lazyT_ask_none _ ((update_of_ne ne ..).trans h₂), PMF.bind_map]
  exact (avg_bind ..).trans_le ((avg_le_avg fun b _ => new a b F F' w).trans_eq (avg_bind ..).symm)
end
omit [NeZero M] in
theorem five_alike (j : Early s K T T') {z} (h : Alike z) (r : ∀ x, z ≠ runAt x) : Coup νL (νB M) ((·, ()) <$> call z) T (early M (.inr z) ()) T'
    fun y U y' U' => y.1 = y'.1 ∧ Early s K U U' :=
  .cell (z := z) (z' := Sum.inl z) id (PMF.map_id _) ((j.alike z h r).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨rfl, j⟩)
    fun _ _ => .ret ⟨rfl, j.put_alike h r _⟩
omit [NeZero M] in
theorem five_base (j : Early s K T T') (n : Common.Dig) (x : Rest) {f : Stream → α} {f' : Stream → α'} {P : α → α' → Prop}
    (h : ∀ u, P (f u) (f' u)) : Coup νL (νB M) (.ask (ledAt n x) fun u => .ret (f u)) T (.ask (.inr (.base n x)) fun u => .ret (f' u)) T'
      fun y U y' U' => P y y' ∧ Early s K U U' :=
  .cell (z := ledAt n x) (z' := Sum.inr (Keyed.Cell.base n x)) id (PMF.map_id _) ((j.base n x).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨h _, j⟩) fun _ _ => .ret ⟨h _, j.put_base n x _⟩
/-- The heads of K, and the head b of the run key with the name c. -/
def With (s : HiddenStore G) (K : ℕ × Bytes → Bytes → Prop) (c : ℕ) (b : Bytes) (x : ℕ × Bytes) (b' : Bytes) : Prop :=
  K x b' ∨ b' = b ∧ ∃ z, s.made.find? (·.2 = c) = some z ∧ z.1 = x
theorem five_name (j : Early s K T T') (snd : Sound s) (len : s.names.length ≤ M) {c : ℕ} (l : c < s.names.length)
    {f : Bytes → Lv α} {f' : Common.Dig → Prog _ (BA M) α'} {P}
    (h : ∀ n U U', Early s (With s K c (List.ofFn n)) U U' → Coup νL (νB M) (f (List.ofFn n)) U (f' n) U' P) :
    Coup νL (νB M) (nameOf 5 s c >>= f) T
      ((extra true s c).serve (early M) () >>= fun _ => .ask (.inr (.name (.ofNat M c, false))) f') T' P := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin M, i.val = c := ⟨⟨c, l.trans_le len⟩, rfl⟩
  have e : Fin.ofNat M i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  have u := j.name i
  rw [e, nameOf, extra]; unfold nameVal at u
  cases o : s.made.find? (·.2 = i.val) with
  | none =>
    rw [o] at u
    have w {U} {U' : Tab (BA M)} (j : Early s K U U') (b) : Early s (With s K i b) U U' :=
      j.weaken fun x b' q => q.elim (j.known x b') fun ⟨_, z, r, _⟩ => by rw [o] at r; cases r
    refine .cell (z := Sum.inr (Names.name i)) (z' := Sum.inr (Keyed.Cell.name (i, false))) (id : Common.Dig → Common.Dig) (PMF.map_id _)
      (u.trans (Option.map_id_apply ..).symm) (fun v _ => ?_) fun _ v => ?_
    exacts [h v _ _ (w j _), h v _ _ (w (j.put_seed i l o _) _)]
  | some x =>
    rw [o] at u
    have w {U} {U' : Tab (BA M)} (j : Early s K U U') {v : Stream} (q : U (runAt x.1) = some v) : Early s (With s K i (List.ofFn (head v))) U U' :=
      j.weaken fun y b' r => r.elim (j.known y b') fun ⟨a, z, r, t⟩ => by
        rw [o] at r; cases r; exact ⟨v, t ▸ q, a ▸ read_head v⟩
    have raw : s.own (1, x.1.1, label "run", x.1.2) = call (Cell.own (1, x.1.1, label "run", x.1.2)) := by
      simp only [HiddenStore.own, snd.plain.none (x := (1, x.1.1, label "run", x.1.2)) (.inl rfl)]
    rw [Option.elim_some, pairAt_eq (by decide), Sum.elim_inl, raw]
    show Coup _ _ (.ask (runAt x.1) fun v : Stream => f (v.read 0 64)) _
      (Prog.ask (R := BA M) (Sum.inl (runAt x.1)) fun _ => Prog.ask (R := BA M) (Sum.inr (Keyed.Cell.name (i, false))) f') _ _
    rcases j.tail x.1 (List.mem_map.2 ⟨x, (find_made snd.valid o).1, rfl⟩) with ⟨a, b⟩ | ⟨v, v', a, b, -⟩
    · refine coup_split (z := runAt x.1) (z₁ := Sum.inl (runAt x.1)) (z₂ := Sum.inr (Keyed.Cell.name (i, false)))
        (fun (u' : Stream) (n : Common.Dig) => headed u' (List.ofFn n)) headed_law (by simp) a b (u.trans (by rw [Option.elim_some, a]; rfl)) fun u' n => ?_
      show Coup _ _ (f ((headed u' (List.ofFn n)).read 0 64)) _ _ _ _
      have := w (j.put_run snd.valid i o a u' n) (update_self ..)
      rw [read_head]; rw [head_headed] at this ⊢; exact h _ _ _ this
    · refine coup_held a (.heldRight b (.heldRight (v := head v) (u.trans (by rw [Option.elim_some, a]; rfl)) ?_))
      show Coup _ _ (f (v.read 0 64)) _ _ _ _; rw [read_head]; exact h _ _ _ (w j a)
theorem five_show (snd : Sound s) (len : s.names.length ≤ M) {c : ℕ} (l : c < s.names.length) (j : Early s K T T') :
    Coup νL (νB M) (five s (.show c)) T ((boxed true s (.show c)).serve (early M) ()) T'
      fun y U y' U' => y = y'.1 ∧ Early s (With s K c y) U U' := by
  rw [boxed, serve_seq, five, ← bind_pure (nameOf 5 s c)]
  exact five_name (f' := fun n => .ret (List.ofFn n, ())) j snd len l fun n U U' j' => .ret ⟨rfl, j'⟩
omit [NeZero M] in
theorem five_side {p : Lv α} (h : Only (fun z => Alike z ∧ ∀ x, z ≠ runAt x) p) (j : Early s K T T') :
    Coup νL (νB M) ((·, ()) <$> p) T ((side p).serve (early M) ()) T' fun y U y' U' => y.1 = y'.1 ∧ Early s K U U' := by
  rw [side, serve_via]
  nth_rewrite 1 [← via_self p]
  rw [via_eq, Functor.map_map, ← id_map (p.serve (fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (early M) t) ())]
  exact .map (coup_serve (a := fun z u => (·, u) <$> call z) (b := fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (early M) t)
    (fun _ U _ U' => Early s K U U') (fun z _ U _ U' ok j => five_alike j ok.1 ok.2) h () T () T' j)
theorem five_svc (snd : Sound s) (len : s.names.length ≤ M) (x : Svc) (ok : Under s.names.length x) (j : Early s K T T') :
    Coup νL (νB M) ((·, ()) <$> five s x) T ((boxed true s x).serve (early M) ()) T' fun y U y' U' => y.1 = y'.1 ∧ Early s K U U' := by
  have down {c b U} {U' : Tab (BA M)} (j' : Early s (With s K c b) U U') : Early s K U U' := j'.weaken fun x b q => j'.known x b (.inl q)
  cases x with
  | g a y =>
    rw [five, boxed]
    cases srcAt s a y with
    | some n =>
      refine five_side (.cells ?_) j
      rcases snd.plain.own (3, n.1, a, n.2) with e | ⟨-, b, e⟩ <;> rw [e] <;>
        exact ⟨⟨.inl ⟨[], by simp, fun u => absurd u.1 (by simp)⟩, by simp [runAt]⟩, fun _ => trivial⟩
    | none =>
      rw [Option.elim_none, Option.elim_none]
      by_cases h : Led y
      · obtain ⟨n, t, rfl⟩ := h
        rw [boxed_led]; exact five_base j n (a, t) (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
      · rw [boxG, dif_neg h]; exact five_alike j (.inr ⟨a, y, rfl, h⟩) (by simp [runAt])
  | «at» c a y ok' =>
    simp only [five, _root_.map_bind, boxed, serve_seq]
    exact five_name (f := fun b => (·, ()) <$> pub (.g a (encode [b] ++ y))) (f' := fun n => .ask (.inr (.base n (a, y))) fun u => .ret (u, ()))
      j snd len ok fun n U U' j' => five_base (down j') n (a, y) (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
  | «show» c =>
    rw [← id_map ((boxed true s (.show c)).serve (early M) ())]
    exact .map ((five_show snd len ok j).mono fun _ _ _ _ u => ⟨u.1, down u.2⟩)
theorem five_prog (snd : Sound s) (len : s.names.length ≤ M) {p : Sv α} (ok : Only (Under s.names.length) p) (j : Early s K T T') :
    Coup νL (νB M) (p.via (five s)) T ((p.via (boxed true s)).serve (early M) ()) T' fun y U y' U' => y = y'.1 ∧ Early s K U U' := by
  rw [serve_via, via_eq, ← id_map (p.serve (fun x t => (boxed true s x).serve (early M) t) ())]
  exact .map (coup_serve (fun _ U _ U' => Early s K U U') (fun y _ U _ U' ok j => five_svc snd len y ok j) ok () T () T' j)
/-- The heads of the layer belong to run keys, and each run key under a shown pair key has one. -/
def HeadsOk (s : HiddenStore G) (hs : Heads) : Prop := (∀ x b, hs.lookup x = some b → x ∈ s.made.map (·.1)) ∧
  ∀ x ∈ s.made.map (·.1), x.1 ∈ keysOf s → (hs.lookup x).isSome
abbrev byHeads (hs : Heads) (x : ℕ × Bytes) (b : Bytes) : Prop := hs.lookup x = some b
omit [NeZero M] in
theorem five_cell {hs : Heads} (ok : HeadsOk s hs) {z} (f : Free (keysOf s) z) (j : Early s (byHeads hs) T T') :
    Coup νL (νB M) ((·, ()) <$> call z) T ((side (lift hs z)).serve (early M) ()) T' fun y U y' U' => y.1 = y'.1 ∧ Early s (byHeads hs) U U' := by
  by_cases r : ∃ x, z = runAt x
  · obtain ⟨x, rfl⟩ := r
    have run : isRun (1, x.1, label "run", x.2) := ⟨rfl, rfl⟩
    have sh : x.1 ∈ keysOf s := f.2 run
    rw [runAt, lift]
    by_cases m : x ∈ s.made.map (·.1)
    · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (ok.2 x m sh)
      obtain ⟨u, a, rfl⟩ := j.known x b e
      rcases j.tail x m with ⟨c, -⟩ | ⟨v, v', c, d, w⟩
      · rw [c] at a; cases a
      · obtain rfl : u = v := Option.some.inj (a.symm.trans c)
        simp only [e, Option.filter_some, run, decide_true, if_true, Option.elim_some]
        exact coup_held (z := runAt x) a (.heldRight (z' := Sum.inl (runAt x)) d (.ret ⟨w.symm, j⟩))
    · have e : hs.lookup x = none := by
        cases e : hs.lookup x with
        | none => rfl
        | some b => exact absurd (ok.1 x b e) m
      simp only [e, Option.filter_none, Option.elim_none]
      exact .cell (z := runAt x) (z' := Sum.inl (runAt x)) id (PMF.map_id _) ((j.free x m).1.trans (Option.map_id_apply ..).symm)
        (fun _ _ => .ret ⟨rfl, j⟩) fun no _ => .ret ⟨rfl, j.put_free m sh no _⟩
  · have e : lift hs z = call z := by
      rcases z with (_ | x | _ | _) | _ <;> try rfl
      have : ¬ isRun x := fun u => r ⟨(x.2.1, x.2.2.2), by obtain ⟨a, b, c, d⟩ := x; obtain ⟨rfl, rfl⟩ := u; rfl⟩
      simp only [lift, this, decide_false]; cases hs.lookup (x.2.1, x.2.2.2) <;> rfl
    rw [e]
    exact five_alike j (.inl ⟨_, f⟩) fun x u => r ⟨x, u⟩
/-- The heads of K, and those of the run keys whose names D lists. -/
def Among (s : HiddenStore G) (K : ℕ × Bytes → Bytes → Prop) (D : List (ℕ × Bytes)) (x : ℕ × Bytes) (b : Bytes) : Prop :=
  K x b ∨ ∃ c z, (c, b) ∈ D ∧ s.made.find? (·.2 = c) = some z ∧ z.1 = x
theorem five_shows (snd : Sound s) (len : s.names.length ≤ M) (l : List ℕ) (hl : ∀ c ∈ l, c < s.names.length) : ∀ D T T', Early s (Among s K D) T T' →
    Coup νL (νB M) ((l.foldlM showOne D).via (five s)) T (((l.foldlM showOne D).via (boxed true s)).serve (early M) ()) T'
      fun y U y' U' => y = y'.1 ∧ (∀ c, c ∈ l ∨ c ∈ D.map (·.1) → c ∈ y.map (·.1)) ∧ Early s (Among s K y) U U' := by
  induction l with
  | nil => exact fun D T T' j => .ret ⟨rfl, fun c m => m.resolve_left List.not_mem_nil, j⟩
  | cons a l ih =>
    intro D T T' j
    simp only [List.foldlM_cons, showOne, Hop.via_bind, via_call, serve_seq, bind_map_left]
    refine (five_show snd len (hl a List.mem_cons_self) j).bind ?_
    rintro b U ⟨b', _⟩ U' ⟨rfl, j'⟩
    refine (ih (fun c m => hl c (List.mem_cons_of_mem _ m)) (D ++ [(a, b)]) U U' (j'.weaken fun x b' q => j'.known x b' ?_)).mono ?_
    · rcases q with q | ⟨c, z, m, e⟩
      · exact .inl (.inl q)
      · rcases List.mem_append.1 m with m | m
        exacts [.inl (.inr ⟨c, z, m, e⟩), by cases List.mem_singleton.1 m; exact .inr ⟨rfl, z, e⟩]
    · rintro y U y' U' ⟨e, m, j⟩
      exact ⟨e, fun c q => m c (by simp only [List.mem_cons, List.map_append, List.mem_append, List.map_cons, List.map_nil] at q ⊢; tauto), j⟩
section
variable {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type}
omit [NeZero M]
theorem leaves_fold {f : σ → γ → Prog Q R σ} (I : σ → Prop) (l : List γ) (h : ∀ s, ∀ a ∈ l, I s → Leaves I (f s a)) : ∀ s, I s → Leaves I (l.foldlM f s) := by
  induction l with
  | nil => exact fun _ i => i
  | cons a l ih =>
    intro s i; rw [List.foldlM_cons]; exact leaves_bind (h s a List.mem_cons_self i) (ih fun s b m => h s b (List.mem_cons_of_mem _ m))
theorem only_fold {ok : Q → Prop} {f : σ → γ → Prog Q R σ} (h : ∀ s a, Only ok (f s a)) (l : List γ) : ∀ s, Only ok (l.foldlM f s) := by
  induction l with
  | nil => exact fun _ => trivial
  | cons a l ih => exact fun s => by rw [List.foldlM_cons]; exact (h s a).bind ih
theorem leaves_through {P : γ → Prop} {p : Prog Q R γ} (h : Leaves P p) (a : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via a) := by
  induction p with
  | ret b => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_bind (leaves_true (a x)) fun r _ => ih r (h r)
end
/-- What the folds of a fall keep. -/
def Grown (s : HiddenStore G) (h : Party G) (t : HiddenStore G) : Prop :=
  Kin s t ∧ keysOf s ⊆ keysOf t ∧ ∀ c ∈ keysOf t, c ∈ keysOf s ∨ c ∈ s.falling h
theorem five_fall {hs : Heads} (snd : Sound s) (len : s.names.length ≤ M) (ok : HeadsOk s hs) (j : Early s (byHeads hs) T T') (h : Party G) :
    Coup νL (νB M) ((fallS s h).via (five s)) T (((fallS s h).via (boxed true s)).serve (early M) ()) T' fun y U y' U' =>
      y = y'.1 ∧ Kin s y.2.1 ∧ HeadsOk y.2.1 (hs ++ y.2.2) ∧ Early y.2.1 (byHeads (hs ++ y.2.2)) U U' := by
  simp only [fallS, Hop.via_bind, serve_seq]
  refine ((five_prog snd len (only_fold (fun s e => ?_) _ _) j).leavesAt (leaves_through (leaves_fold (Grown s h) _ (fun t e m i => ?_) _
    ⟨kin_opening s h, fun _ => id, fun _ => .inl⟩) _)).bind ?_
  · unfold pairUp; split; exacts [trivial, fun _ => trivial]
  · unfold pairUp; split
    · exact i
    · refine leaves_map _ fun b => ⟨i.1.trans (kin_pair ..), fun c u => List.map_subset _ (List.subset_append_left ..) (i.2.1 u), fun c u => ?_⟩
      simp only [keysOf, HiddenStore.showPair, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at u
      exact u.elim (i.2.2 c) fun e => .inr (e ▸ of_decide_eq_true (List.mem_filter.1 m).2)
  rintro s₂ U ⟨_, _⟩ U' ⟨g₂, rfl, j₂⟩
  refine (five_shows (K := byHeads hs) snd len _ (snd.naming h) [] U U' (j₂.weaken fun x b q => j₂.known x b (q.resolve_right (by simp)))).bind ?_
  rintro D U ⟨_, _⟩ U' ⟨rfl, all, j₃⟩
  refine ((five_prog snd len (only_fold (f := sourceUp D) (fun s e => fun _ => trivial) _ _) j₃).leavesAt (leaves_through (leaves_fold (Grown s h) _
    (fun t x m i => ?_) _ g₂) _)).bind ?_
  · refine leaves_map _ fun b => ?_
    have it : ∀ c, .inl c ∈ x.1.items → Item s c := fun c u => ⟨x.1, List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1, u⟩
    refine ⟨⟨i.1.names, i.1.made, i.1.shown, fun d ⟨y, u, w⟩ => ?_, fun u p m => ?_⟩, i.2⟩
    · exact (List.mem_or_eq_of_mem_set u).elim (fun u => i.1.items d ⟨y, u, w⟩) fun e => it d (by rw [e] at w; exact w)
    · exact (List.mem_append.1 m).elim (i.1.plain u p) fun m => by rw [List.mem_singleton.1 m]; exact ⟨.inr rfl, _, rfl⟩
  rintro s₃ U ⟨_, _⟩ U' ⟨g₃, rfl, j₄⟩
  have mk : s₃.made = s.made := g₃.1.made
  have from' {x b} (q : (headsOf s D h).lookup x = some b) : ∃ y ∈ s.made, y.1 = x ∧ y.1.1 ∈ s.falling h ∧ b = bytesBy D (.inl y.2) := by
    obtain ⟨y, m, e⟩ := List.mem_map.1 (lookup_mem q)
    cases e; exact ⟨y, (List.mem_filter.1 m).1, rfl, of_decide_eq_true (List.mem_filter.1 m).2, rfl⟩
  refine .ret ⟨rfl, g₃.1, ⟨fun x b q => ?_, fun x m sh => ?_⟩, (j₄.kin g₃.1.names mk g₃.2.1).weaken fun x b q => j₄.known x b ?_⟩
  · rw [mk]; rw [List.lookup_append, Option.or_eq_some_iff] at q
    exact q.elim (ok.1 x b) fun q => let ⟨y, m, e, _⟩ := from' q.2; List.mem_map.2 ⟨y, m, e⟩
  · rw [mk] at m; rw [List.lookup_append, Option.isSome_or, Bool.or_eq_true]
    refine (g₃.2.2 _ sh).imp (ok.2 x m) fun u => ?_
    obtain ⟨y, m', e'⟩ := List.mem_map.1 m
    subst e'
    cases e : (headsOf s D h).lookup y.1 with
    | some b => rfl
    | none => exact absurd rfl (lookup_none e (y.1, _) (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨m', decide_eq_true u⟩, rfl⟩))
  · rw [byHeads, List.lookup_append, Option.or_eq_some_iff] at q
    refine q.imp id fun q => ?_
    obtain ⟨y, m, rfl, u, rfl⟩ := from' q.2
    have a := all y.2 (.inl (List.mem_append_left _ (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨m, decide_eq_true u⟩, rfl⟩)))
    cases e : D.lookup y.2 with
    | none => obtain ⟨p, n, r⟩ := List.mem_map.1 a; exact absurd r (lookup_none e p n)
    | some b =>
      cases o : s.made.find? (·.2 = y.2) with
      | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 o y m)
      | some z =>
        refine ⟨y.2, z, by simp only [bytesBy, Sum.elim_inl, e, Option.getD_some]; exact lookup_mem e, o, ?_⟩
        exact ((snd.valid.2 z (find_made snd.valid o).1).2 y m).2 (find_made snd.valid o).2
variable (k : Kit G)
def Five (M m : ℕ) (σ : HiddenStore G × Log) (T : Tab LA) (τ : ((HiddenStore G × Log) × Heads) × Unit) (T' : Tab (BA M)) : Prop :=
  τ.1.1 = σ ∧ σ.1.disclosed = [] ∧ Sound σ.1 ∧ σ.1.names.length + m ≤ M ∧ HeadsOk σ.1 τ.1.2 ∧ Early σ.1 (byHeads τ.1.2) T T'
omit [NeZero M] in
theorem HeadsOk.next {s' : HiddenStore G} {hs} (ok : HeadsOk s hs) (n : Next s s') : HeadsOk s' hs := by
  have ks : keysOf s' = keysOf s := congrArg (List.map _) n.2.1.2.1
  unfold HeadsOk; rw [ks]
  obtain ⟨-, -, ⟨-, b⟩ | ⟨e, -, b, -⟩ | ⟨key, -, b, nk⟩⟩ := n <;> rw [b]
  exacts [ok, ok, ⟨fun x c q => by rw [List.map_append]; exact List.mem_append_left _ (ok.1 x c q), fun x m u => by
    rw [List.map_append, List.mem_append] at m
    exact m.elim (ok.2 x · u) fun m => absurd u ((show x = key by simpa using m) ▸ nk)⟩]
theorem five_step (x : SecretCall G) (m σ T τ T') (h : Five M (m + (!Sec.isOra x).toNat) σ T τ T') :
    Coup νL (νB M) (noted k (levelP k) x σ) T (Law.nest (host true k) (early M) x τ) T' fun y U y' U' => y.1 = y'.1 ∧ Five M m y.2 U y'.2 U' := by
  obtain ⟨⟨⟨s, g⟩, hs⟩, _⟩ := τ
  obtain ⟨rfl, sh, snd, l1, ok, j⟩ := h
  dsimp only at sh snd l1 ok j
  by_cases hw : IsFall x
  · cases x <;> try exact hw.elim
    rw [noted, levelP, Law.nest, host, serve_map, Functor.map_map, Functor.map_map]
    refine .map ((five_fall snd (by omega) ok j _).mono ?_)
    rintro v U ⟨v', _⟩ U' ⟨rfl, kin, ok', j'⟩
    exact ⟨rfl, rfl, kin.shown.trans sh, kin.sound snd, by dsimp only; rw [kin.names]; omega, ok', j'⟩
  rw [noted, levelP_rest k s hw, Law.nest, host_rest true k hw, rest, serve_map, Functor.map_map]
  cases o : op s x with
  | some p =>
    rw [level_five k s o sh, Option.elim_some, serve_map, Functor.map_map, Functor.map_map]
    refine .map ((five_prog snd (by omega) (under_op s o snd.valid) j).mono ?_)
    rintro v U ⟨v', _⟩ U' ⟨rfl, j'⟩
    exact ⟨rfl, by rw [note_op k o], sh, snd, by dsimp only; omega, ok, j'⟩
  | none =>
    have msg : Sec.isOra x = true → Leaves (fun r => r.2 = s) (level k 5 s x) := fun a => by
      cases x <;> first | exact leaves_map _ fun _ => rfl | cases a
    rw [Option.elim_none, noted, Hop.via_map, side, Hop.via_map, serve_map, Functor.map_map]
    have c := coup_serve (a := fun z u => (·, u) <$> call z) (b := fun z t => (side (M := M) (lift hs z)).serve (early M) t)
      (fun _ U _ U' => Early s (byHeads hs) U U') (fun z _ U _ U' f j => five_cell ok f j) (free_level k snd.plain o hw) () T () T' j
    have c' : Coup νL (νB M) (level k 5 s x) T ((side ((level k 5 s x).via (lift hs))).serve (early M) ())
        T' fun y U y' U' => y = y'.1 ∧ Early s (byHeads hs) U U' := by
      have e : (side ((level k 5 s x).via (lift hs))).serve (early M) () =
          (level k 5 s x).serve (fun z t => (side (M := M) (lift hs z)).serve (early M) t) () := by
        rw [side, serve_via, serve_via]; congr 1; funext z t; rw [side, serve_via]
      rw [e]
      nth_rewrite 1 [← via_self (level k 5 s x)]
      rw [via_eq, ← id_map ((level k 5 s x).serve (fun z t => (side (M := M) (lift hs z)).serve (early M) t) ())]
      exact .map c
    refine .map ?_
    by_cases a : Sec.isOra x
    · refine (c'.leavesAt (msg a)).mono ?_
      rintro ⟨v, s'⟩ U ⟨_, _⟩ U' ⟨rfl, rfl, j'⟩
      exact ⟨rfl, rfl, sh, snd, by dsimp only at *; omega, ok, j'⟩
    · refine (c'.leavesAt (next_level k s o hw)).mono ?_
      rintro ⟨v, s'⟩ U ⟨_, _⟩ U' ⟨n, rfl, j'⟩
      have := (snd.next n).2
      simp only [a, Bool.not_false, Bool.toNat_true] at l1
      exact ⟨rfl, rfl, n.1.trans sh, (snd.next n).1, by dsimp only at *; omega, ok.next n, j'.next n⟩
theorem five_le (C : Caller G) {N : ℕ} (hN : Sends Sec.isOra C N) (l : N ≤ M) :
    (lvlP k).chance C ≤ (Keyed.early (may M) fun _ : Rest => unif Stream).chance ((layer M true k).run C) := by
  rw [early_eq, Hop.box, comp_on]
  refine on_le_count Sec.isOra N (Five M) (.draw fun x => .ret ⟨rfl, rfl, rfl, sound_first x, by simpa, ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩, ?_⟩)
    (five_step k) (fun b m σ U τ U' h => ?_) hN
  · exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ => rfl⟩
  · rw [← h.1]; exact le_of_eq (congrArg (fun c => (PMF.pure c : PMF Bool) true) (by simp))
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
