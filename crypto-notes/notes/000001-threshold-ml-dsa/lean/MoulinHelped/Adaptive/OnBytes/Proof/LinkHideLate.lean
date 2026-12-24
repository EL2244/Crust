-- Counterpart under static corruption: `MoulinHelped.Proof.LinkHideLate`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideCells
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {M : ℕ}

abbrev ownAt (c : ℕ) (x : Rest) : Cell ⊕ Names := .inl (.own (2, c, x.1, x.2))
theorem Alike.ne_own {z} (h : Alike z) (c x) : z ≠ ownAt c x := by
  rintro rfl; rcases h with ⟨_, h⟩ | ⟨w, y, e, -⟩
  exacts [h.1 rfl, by cases e]
structure Late (T : Tab (BA M)) (T' : Tab LA) : Prop where
  alike : ∀ z, Alike z → T' z = T (.inl z)
  base : ∀ n x, T' (ledAt n x) = T (.inr (.base n x))
  own : ∀ (h : Fin M) x, T' (ownAt h x) = T (.inr (.own (h, false) x))
variable {T : Tab (BA M)} {T' : Tab LA}
theorem Late.put_alike (j : Late T T') {z} (h : Alike z) (v) : Late (update T (.inl z) v) (update T' z v) := by
  refine ⟨fun z' h' => ?_, fun n x => ?_, fun c x => ?_⟩
  · by_cases e : z' = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (by simpa using e), j.alike z' h']
  · rw [update_of_ne (h.ne_led n x).symm, update_of_ne (by simp), j.base]
  · rw [update_of_ne (h.ne_own c x).symm, update_of_ne (by simp), j.own]
theorem Late.put_base (j : Late T T') (n x) (v : Option Stream) :
    Late (update T (.inr (.base n x)) v) (update T' (ledAt n x) v) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c y => ?_⟩
  · rw [update_of_ne (h'.ne_led n x), update_of_ne (by simp), j.alike z' h']
  · by_cases e : n' = n ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne fun u => e (ledAt_inj u), update_of_ne (by simpa using e), j.base]
  · rw [update_of_ne (by simp), update_of_ne (by simp), j.own]
theorem Late.put_own (j : Late T T') (h : Fin M) (x) (v : Option Stream) :
    Late (update T (.inr (.own (h, false) x)) v) (update T' (ownAt h x) v) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c y => ?_⟩
  · rw [update_of_ne (h'.ne_own _ x), update_of_ne (by simp), j.alike z' h']
  · rw [update_of_ne (by simp), update_of_ne (by simp), j.base]
  · by_cases e : c = h ∧ y = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne (by simpa [Fin.val_inj, Prod.ext_iff] using e), update_of_ne (by simpa using e), j.own]
structure Lists (l : List (Hd M × Common.Dig)) (sh : List (ℕ × Bytes)) : Prop where
  long : ∀ p ∈ sh, ∃ n : Common.Dig, p.2 = List.ofFn n
  find : ∀ n : Common.Dig, (sh.find? (·.2 = List.ofFn n)).map (·.1) = (l.find? (·.2 = n)).map (·.1.1.val)
  look : ∀ h : Fin M, sh.lookup h.val = (l.find? (·.1 = (h, false))).map (List.ofFn ·.2)
  named : ∀ p ∈ l, p.1.2 = false
variable {l : List (Hd M × Common.Dig)} {sh : List (ℕ × Bytes)}
theorem Lists.old (j : Lists l sh) {c : ℕ} {x : Bytes} (e : sh.lookup c = some x) : Lists l (sh ++ [(c, x)]) := by
  have m := lookup_mem e
  refine ⟨fun p q => ?_, fun n => ?_, fun h => ?_, j.named⟩
  · rcases List.mem_append.1 q with q | q
    exacts [j.long p q, by rw [List.mem_singleton.1 q]; exact j.long _ m]
  · rw [← j.find, List.find?_append]
    cases f : sh.find? (·.2 = List.ofFn n) with
    | some y => rfl
    | none => rw [Option.none_or, List.find?_singleton, if_neg (List.find?_eq_none.1 f _ m)]
  · rw [← j.look, List.lookup_append]
    cases f : sh.lookup h.val with
    | some y => rfl
    | none => rw [Option.none_or, List.lookup_cons, beq_false_of_ne (lookup_none f _ m).symm]; rfl
theorem Lists.new (j : Lists l sh) (h : Fin M) (n : Common.Dig) : Lists (l ++ [((h, false), n)]) (sh ++ [(h.val, List.ofFn n)]) := by
  refine ⟨fun p q => ?_, fun n' => ?_, fun h' => ?_, fun p q => ?_⟩
  · rcases List.mem_append.1 q with q | q
    exacts [j.long p q, by rw [List.mem_singleton.1 q]; exact ⟨n, rfl⟩]
  · rw [List.find?_append, List.find?_append, Option.map_or, Option.map_or, j.find]
    congr 1
    simp only [List.find?_singleton, List.ofFn_inj, decide_eq_true_eq]; split <;> rfl
  · rw [List.lookup_append, List.find?_append, Option.map_or, j.look]
    congr 1
    by_cases e : h = h'
    · simp [e]
    · have : (h'.val == h.val) = false := beq_false_of_ne fun u => e (Fin.ext u.symm)
      simp [List.lookup_cons, this, e]
  · rcases List.mem_append.1 q with q | q
    exacts [j.named p q, by rw [List.mem_singleton.1 q]]
theorem find_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]
theorem Lists.led (j : Lists l sh) {a : Bytes} (ok : a ≠ label "audit") (n : Common.Dig) (y : Bytes) :
    (sh.find? fun p => a ≠ label "audit" ∧ encode [p.2] <+: encode [List.ofFn n] ++ y) = sh.find? (·.2 = List.ofFn n) := by
  refine find_congr fun p m => decide_eq_decide.2 ⟨fun ⟨_, t, e⟩ => ?_, fun e => ⟨ok, e ▸ List.prefix_append ..⟩⟩
  obtain ⟨n', e'⟩ := j.long p m
  rw [e'] at e ⊢; rw [(led_inj e).1]
theorem Lists.unled (j : Lists l sh) (a : Bytes) {y : Bytes} (h : ¬ Led y) :
    (sh.find? fun p => a ≠ label "audit" ∧ encode [p.2] <+: y) = none :=
  List.find?_eq_none.2 fun p m u => by
    obtain ⟨n, e⟩ := j.long p m
    exact h ⟨n, e ▸ (of_decide_eq_true u).2⟩

/-! ## The state of level 6 -/
variable {G : Setup} {α β : Type} {s : HiddenStore G} {f : List (Place × Stated × ℕ)} {hs : Heads}
/-- f states what s states, and the heads hs at the cells of run keys. -/
def Fx (s : HiddenStore G) (f : List (Place × Stated × ℕ)) (hs : Heads) : Prop := ∀ p : Place,
  f.lookup p = if isRun p then (hs.lookup (p.2.1, p.2.2.2)).map fun b => (Stated.head b, 0) else s.fixed.lookup p
abbrev up (s : HiddenStore G) (sh : List (ℕ × Bytes)) (f : List (Place × Stated × ℕ)) : HiddenStore G := { s with disclosed := sh, fixed := f }
theorem Fx.unnamed (fx : Fx s f hs) (pl : Plain s) : Unnamed (up s sh f) := fun x e => by
  show f.lookup x = none
  rw [fx, if_neg fun u => by rw [isRun, e] at u; exact absurd u.1 (by decide), pl.none (.inr e)]
theorem Fx.own (fx : Fx s f hs) {x : Place} (h : ¬ isRun x) : (up s sh f).own x = s.own x := by
  unfold HiddenStore.own; rw [show (up s sh f).fixed.lookup x = s.fixed.lookup x from (fx x).trans (if_neg h)]
theorem Fx.put (fx : Fx s f hs) {s' : HiddenStore G} {p : Place × Stated × ℕ} (h : ¬ isRun p.1) (e : s'.fixed = s.fixed ++ [p]) :
    Fx s' (f ++ [p]) hs := fun x => by
  rw [e, List.lookup_append, List.lookup_append, fx]
  split_ifs with c
  · have : (x == p.1) = false := beq_false_of_ne fun u => h (u ▸ c)
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons, this, List.lookup_nil, Option.or_none]
  · rfl
def runEntry (x : (ℕ × Bytes) × Bytes) : Place × Stated × ℕ := ((1, x.1.1, label "run", x.1.2), .head x.2, 0)
theorem lookup_runs (H : Heads) (p : Place) :
    (H.map runEntry).lookup p = if isRun p then (H.lookup (p.2.1, p.2.2.2)).map fun b => (Stated.head b, 0) else none := by
  induction H with
  | nil => simp
  | cons x H ih =>
    obtain ⟨⟨c, y⟩, b⟩ := x; obtain ⟨a, c', w, y'⟩ := p
    rw [List.map_cons, runEntry, List.lookup_cons, List.lookup_cons, ih]
    by_cases r : isRun (a, c', w, y')
    · obtain ⟨rfl, rfl⟩ : a = 1 ∧ w = label "run" := r
      have r : isRun (1, c', label "run", y') := ⟨rfl, rfl⟩
      simp only [if_pos r]
      by_cases e : c' = c ∧ y' = y
      · obtain ⟨rfl, rfl⟩ := e; simp
      · rw [beq_false_of_ne (by simpa using e), beq_false_of_ne (by simpa using e)]
    · simp only [if_neg r]
      rw [beq_false_of_ne fun u => r (by cases u; exact ⟨rfl, rfl⟩)]
theorem Fx.runs (fx : Fx s f hs) (H : Heads) : Fx s (f ++ H.map runEntry) (hs ++ H) := fun x => by
  rw [List.lookup_append, List.lookup_append, fx, lookup_runs]
  split_ifs
  exacts [by rw [Option.map_or], Option.or_none]
theorem lift_plain {x : Place} (h : ¬ isRun x) : lift hs (.inl (.own x)) = own x := by
  rw [lift]; cases hs.lookup (x.2.1, x.2.2.2) <;> simp [Option.filter, h]
theorem cells_map (g : α → β) (p : Sh α) : cells (g <$> p) = g <$> cells p := Hop.via_map ..
theorem cells_bind (p : Sh α) (g : α → Sh β) : cells (p >>= g) = cells p >>= fun a => cells (g a) := Hop.via_bind ..
theorem raw_lift (x : Place) : (cells (call (Cell.own x))).via (lift hs) = lift hs (.inl (.own x)) := via_call (lift hs) (.inl (.own x))
theorem own_six (fx : Fx s f hs) (pl : Plain s) (x : Place) : cells ((up s sh f).own x) = (cells (s.own x)).via (lift hs) := by
  by_cases r : isRun x
  · have e : s.own x = call (Cell.own x) := by unfold HiddenStore.own; rw [pl.none (.inl r.1)]
    rw [e, raw_lift, lift]
    unfold HiddenStore.own
    rw [show (up s sh f).fixed.lookup x = _ from (fx x).trans (if_pos r)]
    cases hs.lookup (x.2.1, x.2.2.2) <;> simp only [Option.filter, r, decide_true, if_true, Option.map] <;> rfl
  · rw [fx.own r]
    rcases pl.own x with e | ⟨-, b, e⟩ <;> rw [e]
    · rw [raw_lift, lift_plain r]; rfl
    · rw [cells_map, Hop.via_map, raw_lift, lift_plain r]; rfl
theorem prf_six (fx : Fx s f hs) (pl : Plain s) (key w y) :
    cells ((up s sh f).ask (.prf key w y)) = (cells (s.ask (.prf key w y))).via (lift hs) := by
  show cells (match (if w = label "pair" then (s.kemOf key y).map (0, ·) else (s.shownPairs.find? (·.2 = key)).map (1, ·.1) : Option (Fin 4 × ℕ)) with
    | some x => (up s sh f).own (x.1, x.2, w, y) | none => call (Cell.pub (.prf key w y))) = _
  simp only [HiddenStore.ask]
  split
  · next e => simp only [e]; exact own_six fx pl _
  · next e => simp only [e]; rfl
theorem kem_six (fx : Fx s f hs) (pl : Plain s) (e y) : cells ((up s sh f).kemAt e y) = (cells (s.kemAt e y)).via (lift hs) := by
  cases e with
  | inr b => exact prf_six fx pl ..
  | inl c =>
    simp only [HiddenStore.kemAt, Sum.elim_inl]
    by_cases u : c ∈ s.shownKems
    · rw [if_pos u, if_pos u]; exact prf_six fx pl ..
    · rw [if_neg u, if_neg u, raw_lift, lift_plain fun r => absurd r.1 (by simp)]; rfl
theorem pair_six (fx : Fx s f hs) (pl : Plain s) (e w y) : pairAt 6 (up s sh f) e w y = (pairAt 5 s e w y).via (lift hs) := by
  rw [pairAt_eq (by decide), pairAt_eq (by decide)]
  cases e; exacts [own_six fx pl _, prf_six fx pl ..]
theorem level_rest (k : Kit G) (fx : Fx s f hs) (pl : Plain s) {x : SecretCall G} (h : op s x = none) (hw : ¬ IsFall x) :
    level k 6 (up s sh f) x = (fun r => (r.1, up r.2 sh f)) <$> (level k 5 s x).via (lift hs) := by
  have note (s : HiddenStore G) (n x) : (up s sh f).note n x = up (s.note n x) sh f := by
    unfold HiddenStore.note; split_ifs <;> rfl
  cases x with
  | ask g =>
    cases g with
    | hash y => rfl
    | g => cases h
    | prf key w y => simp only [level, askAt_prf (show 4 ≤ 5 by decide), askAt_prf (show 4 ≤ 6 by decide), prf_six fx pl, Hop.via_map, Functor.map_map]
  | hash | hedge | source => rfl
  | seed => exact congrArg (fun z => (pure (s.names.length, z) : Lv _)) (note { s with names := s.names ++ [.inl s.names.length], namesOf := s.namesOf ++ [s.owner] } ..)
  | nonce => exact congrArg (Prog.draw _) (funext fun b => congrArg (fun z => (Prog.ret (List.ofFn b, z) : Lv _)) (note ..))
  | enc e =>
    cases e with
    | inl a =>
      simp only [level, HiddenStore.answer]
      cases s.owner with
      | none => rfl
      | some g =>
        refine congrArg (Prog.draw _) (funext fun m => congrArg Prog.ret ?_)
        rw [show HiddenStore.May k (up s sh f) g a = s.May k g a from rfl]
        split_ifs <;> exact Prod.ext rfl (by dsimp only; rw [← note])
    | inr b => exact congrArg (Prog.draw _) (funext fun m => congrArg Prog.ret (congrArg _ (note { s with kems := s.kems ++ [_] } ..)))
  | pair h' ct n x y =>
    have kem := kem_six (s := { s with pairsOf := s.pairsOf ++ [some h'] }) (sh := sh) fx pl
    simp only [level, HiddenStore.answer, cells_map, Hop.via_map, Functor.map_map]
    show _ <$> cells (match s.hiddenKem n with | none => _ | some a => _) = _ <$> (cells (match s.hiddenKem n with | none => _ | some a => _)).via _
    cases s.hiddenKem n with
    | none =>
      simp only [cells_bind, Hop.via_bind, ← kem, _root_.map_bind]; rfl
    | some a =>
      rw [show HiddenStore.dec k (up s sh f) h' ct = s.dec k h' ct from rfl]; dsimp only
      by_cases hc : ∃ c, s.dec k h' ct = .inl c ∧ c ∉ s.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ s.edges
      · erw [if_pos hc, if_pos hc]; rfl
      · erw [if_neg hc, if_neg hc]; simp only [cells_map, Hop.via_map, ← kem, Functor.map_map]
  | outside h ct y => simp only [level, HiddenStore.answer, cells_map, Hop.via_map, ← kem_six (sh := sh) fx pl, Functor.map_map]; rfl
  | run n y =>
    simp only [level]
    by_cases c : ∃ c, s.pairs.getD n (.inr []) = .inl c ∧ c ∉ s.shownPairs.map (·.1)
    · rw [if_pos c, if_pos c]
      obtain ⟨c, e, u⟩ := c
      simp only [HiddenStore.answer, e]; rw [if_neg u, if_neg u]; rfl
    · rw [if_neg c, if_neg c, pair_six fx pl, Hop.via_map, Functor.map_map]
  | tag n y => simp only [level, pair_six fx pl, Hop.via_map, Functor.map_map]
  | check n y τ =>
    simp only [level, HiddenStore.answer]; rw [if_neg (by decide : ¬ 6 < 5), if_neg (by decide : ¬ 5 < 5)]; split_ifs
    · rfl
    · rw [cells_map, cells_map, Hop.via_map, Functor.map_map]
      cases s.pairs.getD n (.inr []) with
      | inl c => simp only [HiddenStore.prfAt, Sum.elim_inl]; rw [raw_lift, lift_plain fun r => echo_ok r.2]; rfl
      | inr b => simp only [HiddenStore.prfAt, Sum.elim_inr]; rw [prf_six fx pl]
  | onlinePad n y b => simp only [level, pair_six fx pl, drawn, Hop.via_map, Functor.map_map]
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    · cases h
    · simp only [level, pair_six fx pl, Hop.via_map, Functor.map_map]
  | fall => exact (hw trivial).elim
  | _ => cases h
theorem only_lift {P : List ℕ} {p : Lv α} (h : Only (Free P) p) : Only Alike (p.via (lift hs)) := by
  induction p with
  | ret a => trivial
  | draw q g ih => exact fun b => ih b (h b)
  | ask z g ih =>
    refine Only.bind (p := lift hs z) ?_ fun r => ih r (h.2 r)
    have a : Alike z := .inl ⟨P, h.1⟩
    rcases z with (_ | x | _ | _) | _ <;> try exact ⟨a, fun _ => trivial⟩
    rw [lift]; cases (hs.lookup (x.2.1, x.2.2.2)).filter fun _ => isRun x <;> exact ⟨a, fun _ => trivial⟩
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (a : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) :
    Leaves P (p.via a) := by
  induction p with
  | ret a => exact h
  | draw q g ih => exact fun b => ih b (h b)
  | ask z g ih => exact Hop.leaves_bind (Hop.leaves_true (a z)) fun r _ => ih r (h r)
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
