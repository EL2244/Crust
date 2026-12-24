-- Counterpart under static corruption: `MoulinHelped.Proof.LinkHideSix`.
import Common.Hops.Proof.On
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideLate
open Common Common.Hop MoulinMajority.Linking.Hide
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {α : Type} {M : ℕ} {T : Tab (BA M)} {T' : Tab LA} {l : List (Hd M × Common.Dig)} {sh : List (ℕ × Bytes)}

abbrev Both (l : List (Hd M × Common.Dig)) (T : Tab (BA M)) (sh : List (ℕ × Bytes)) (T' : Tab LA) : Prop := Lists l sh ∧ Late T T'
theorem six_alike {β : Type} (j : Late T T') {z} (h : Alike z) (b : β) : Coup (νB M) νL (late M (.inr z) l) T ((·, b) <$> call z) T'
    fun y U y' U' => y.1 = y'.1 ∧ y.2 = l ∧ y'.2 = b ∧ Late U U' :=
  .cell (z := Sum.inl z) (z' := z) id (PMF.map_id _) ((j.alike z h).trans (Option.map_id_apply ..).symm)
    (fun _ _ => .ret ⟨rfl, rfl, rfl, j⟩) fun _ _ => .ret ⟨rfl, rfl, rfl, j.put_alike h _⟩
theorem six_base (j : Both l T sh T') (n : Common.Dig) (x : Rest) :
    Coup (νB M) νL (.ask (.inr (.base n x)) fun u => .ret (u, l)) T (.ask (ledAt n x) fun u => .ret (u, sh)) T'
      fun (y : Stream × _) U (y' : Stream × _) U' => y.1 = y'.1 ∧ Both y.2 U y'.2 U' :=
  .cell (z := Sum.inr (Keyed.Cell.base n x)) (z' := ledAt n x) id (PMF.map_id _) ((j.2.base n x).trans (Option.map_id_apply ..).symm)
    (fun _ _ => .ret ⟨rfl, j⟩) fun _ _ => .ret ⟨rfl, j.1, j.2.put_base n x _⟩
theorem six_own (j : Both l T sh T') (h : Fin M) (x : Rest) :
    Coup (νB M) νL (.ask (.inr (.own (h, false) x)) fun u => .ret (u, l)) T (.ask (ownAt h x) fun u => .ret (u, sh)) T'
      fun (y : Stream × _) U (y' : Stream × _) U' => y.1 = y'.1 ∧ Both y.2 U y'.2 U' :=
  .cell (z := Sum.inr (Keyed.Cell.own (h, false) x)) (z' := ownAt h x) id (PMF.map_id _)
    ((j.2.own h x).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨rfl, j⟩) fun _ _ => .ret ⟨rfl, j.1, j.2.put_own h x _⟩
theorem Only.mono {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {p : Prog Q R α} (h : Only ok p) (u : ∀ x, ok x → ok' x) : Only ok' p := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨u x h.1, fun r => ih r (h.2 r)⟩
theorem six_side (j : Late T T') {p : Lv α} (h : Only Alike p) : Coup (νB M) νL ((side p).serve (late M) l) T p T'
    fun y U y' U' => y.1 = y' ∧ y.2 = l ∧ Late U U' := by
  have c := coup_serve (b := fun z u => (·, u) <$> call z) (a := fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (late M) t)
    (fun t U _ U' => t = l ∧ Late U U') (fun z _ U _ U' ok j => (six_alike j.2 ok ()).mono
      fun _ _ _ _ u => ⟨u.1, u.2.1.trans j.1, u.2.2.2⟩) h l T () T' ⟨rfl, j⟩
  rw [side, serve_via]
  nth_rewrite 2 [← via_self p]
  rw [via_eq, ← id_map (p.serve (fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (late M) t) l)]
  exact .map c
theorem extra_false (s : HiddenStore G) (c) : extra (M := M) false s c = pure () := by
  unfold extra; cases s.made.find? (·.2 = c) <;> rfl
variable [NeZero M] {s : HiddenStore G} {f : List (Place × Stated × ℕ)} {hs : Heads}
theorem fin_of {c : ℕ} (u : c < M) : ∃ i : Fin M, i.val = c ∧ Fin.ofNat M c = i := ⟨⟨c, u⟩, rfl, Fin.ext (Nat.mod_eq_of_lt u)⟩
theorem six_svc (fx : Fx s f hs) (pl : Plain s) (sh₀) (x : Svc) (ok : Under M x) (j : Both l T sh T') :
    Coup (νB M) νL ((boxed false s x).serve (late M) l) T (six (up s sh₀ f) x sh) T' fun y U y' U' => y.1 = y'.1 ∧ Both y.2 U y'.2 U' := by
  cases x with
  | g a y =>
    rw [boxed, six, show srcAt (up s sh₀ f) a y = srcAt s a y from rfl]
    cases srcAt s a y with
    | some n =>
      have r : ¬ isRun (3, n.1, a, n.2) := fun r => absurd r.1 (by simp)
      rw [Option.elim_some, Option.elim_some, fx.own r, ← id_map ((side _).serve _ _)]
      refine .map ((six_side j.2 ((Only.cells (free_own pl (x := (3, n.1, a, n.2)) ⟨by simp, fun u => (r u).elim⟩)).mono fun _ u => .inl ⟨_, u⟩)).mono ?_)
      rintro ⟨v, _⟩ U v' U' ⟨rfl, rfl, j'⟩
      exact ⟨rfl, j.1, j'⟩
    | none =>
    rw [Option.elim_none, Option.elim_none]
    by_cases h : Led y
    · obtain ⟨n, t, rfl⟩ := h
      rw [boxed_led]
      show Coup _ _ (second (Key.rd n (a, t) l (Key.shownAt (may M) l n (a, t))) >>= fun r => .ret (r.1, r.2)) _ _ _ _
      by_cases ok : a = label "audit"
      · have e : Key.shownAt (may M) l n (a, t) = none := by simp [Key.shownAt, ok]
        have e' : (sh.find? fun p => a ≠ label "audit" ∧ encode [p.2] <+: encode [List.ofFn n] ++ t) = none := by simp [ok]
        rw [e, e']; exact six_base j n (a, t)
      · have e : Key.shownAt (may M) l n (a, t) = (l.find? (·.2 = n)).map (·.1) := by simp [Key.shownAt, ok]
        have f := j.1.find n
        rw [e, j.1.led ok]
        cases o : l.find? (·.2 = n) with
        | none => rw [o, Option.map_none, Option.map_eq_none_iff] at f; rw [f]; exact six_base j n (a, t)
        | some p =>
          rw [o, Option.map_some, Option.map_eq_some_iff] at f
          obtain ⟨q, f, c⟩ := f
          have q2 : q.2 = List.ofFn n := by simpa using List.find?_some f
          have p2 : p.1 = (p.1.1, false) := Prod.ext rfl (j.1.named p (List.mem_of_find?_eq_some o))
          rw [f, Option.map_some, p2]
          simp only [q2, c, List.drop_left]
          exact six_own j p.1.1 (a, t)
    · rw [boxG, dif_neg h, j.1.unled a h]
      have c := six_alike (l := l) j.2 (z := .inl (.pub (.g a y))) (.inr ⟨a, y, rfl, h⟩) sh
      exact c.mono fun _ _ _ _ u => ⟨u.1, u.2.1 ▸ u.2.2.1 ▸ j.1, u.2.2.2⟩
  | «at» c a y ok' => obtain ⟨i, rfl, e⟩ := fin_of ok; rw [boxed, extra_false, pure_bind, e]; exact six_own j i (a, y)
  | «show» c =>
    obtain ⟨i, rfl, e⟩ := fin_of ok
    have f := j.1.look i
    rw [boxed, extra_false, pure_bind, e, six]
    show Coup _ _ (second (Key.lateCall (may M) (.show (i, false)) l) >>= fun r => .ret (List.ofFn r.1, r.2)) _ _ _ _
    rw [Key.lateCall]; split
    · next p o =>
      rw [show l.find? (·.1 = (i, false)) = some p by convert o] at f
      rw [f]; exact .ret ⟨rfl, j.1.old f, j.2⟩
    · next o =>
      rw [show l.find? (·.1 = (i, false)) = none by convert o] at f
      rw [f]; exact .draw fun n => .ret ⟨rfl, j.1.new i n, j.2⟩
omit [NeZero M] in
theorem coup_fold {Q Q' Z Z' σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)}
    {ν' : (z : Z') → PMF (V' z)} {g : σ → α → Prog Q R σ} {a : (x : Q) → ρ → Prog Z V (R x × ρ)} {g' : τ → α → Prog Q' R' τ}
    {a' : (x : Q') → Prog Z' V' (R' x)} (J : List α → σ × ρ → Tab V → τ → Tab V' → Prop) (L : List α)
    (one : ∀ done b y U t U', b ∈ L → J done y U t U' → Coup ν ν' ((g y.1 b).serve a y.2) U ((g' t b).via a') U' (J (done ++ [b]))) :
    ∀ done y U t U', J done y U t U' → Coup ν ν' ((L.foldlM g y.1).serve a y.2) U ((L.foldlM g' t).via a') U' (J (done ++ L)) := by
  induction L with
  | nil => intro done y U t U' j; rw [List.append_nil]; exact .ret j
  | cons b L ih =>
    intro done y U t U' j
    rw [List.foldlM_cons, List.foldlM_cons, List.append_cons, serve_seq, Hop.via_bind]
    exact (one done b y U t U' List.mem_cons_self j).bind (ih (fun d b s U t U' m => one d b s U t U' (List.mem_cons_of_mem _ m)) _)
/-- The state t of level 6 stands for s', which a fall has made of s. -/
def Stands (s s' : HiddenStore G) (sh : List (ℕ × Bytes)) (hs : Heads) (t : HiddenStore G) : Prop :=
  (∃ f, t = up s' sh f ∧ Fx s' f hs) ∧ Kin s s' ∧ s'.namesOf = s.namesOf
/-- The names read so far have the bytes that level 6 holds. -/
def Holds (done : List ℕ) (D sh : List (ℕ × Bytes)) : Prop := (∀ c b, D.lookup c = some b → sh.lookup c = some b) ∧ ∀ c ∈ done, (D.lookup c).isSome
omit [NeZero M] in
theorem Holds.put {done D sh sh' c b} (h : Holds done D sh) (grow : ∀ c b, sh.lookup c = some b → sh'.lookup c = some b) (e : sh'.lookup c = some b) :
    Holds (done ++ [c]) (D ++ [(c, b)]) sh' := by
  refine ⟨fun c' b' u => ?_, fun c' m => ?_⟩ <;> rw [List.lookup_append] at *
  · cases o : D.lookup c' with
    | some x => rw [o] at u; cases u; exact grow _ _ (h.1 _ _ o)
    | none =>
      rw [o, Option.none_or, List.lookup_cons] at u
      split at u
      · next q => cases u; rw [beq_iff_eq.1 q]; exact e
      · cases u
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨x, o⟩ := Option.isSome_iff_exists.1 (h.2 c' m); rw [o]; rfl
    · rw [List.mem_singleton.1 m]; cases D.lookup c <;> simp
omit [NeZero M] in
theorem Holds.bytes {done D sh} (h : Holds done D sh) {e : ℕ ⊕ Bytes} (m : ∀ c, e = .inl c → c ∈ done) : bytesBy sh e = bytesBy D e := by
  cases e with
  | inr b => rfl
  | inl c => obtain ⟨x, o⟩ := Option.isSome_iff_exists.1 (h.2 c (m c rfl)); simp only [bytesBy, Sum.elim_inl, o, h.1 _ _ o]
abbrev svc (s : HiddenStore G) (x : Svc) (l : List (Hd M × Common.Dig)) := (boxed (M := M) false s x).serve (late M) l
theorem six_show (j : Both l T sh T') {c : ℕ} (lt : c < M) {done D} (h : Holds done D sh) (t : HiddenStore G) (f) :
    Coup (νB M) νL ((showOne D c).serve (svc s) l) T (cells (HiddenStore.name (up t sh f) c)) T'
      fun y U t' U' => ∃ sh', t' = up t sh' f ∧ Both y.2 U sh' U' ∧ Holds (done ++ [c]) y.1 sh' := by
  obtain ⟨i, rfl, e⟩ := fin_of lt
  have o' := j.1.look i
  rw [showOne, serve_map, serve_call, svc, boxed, extra_false, pure_bind, e, HiddenStore.name]
  show Coup _ _ (_ <$> (second (Key.lateCall (may M) (.show (i, false)) l) >>= fun r => .ret (List.ofFn r.1, r.2))) _ _ _ _
  rw [Key.lateCall]; split
  · next p o =>
    rw [show l.find? (·.1 = (i, false)) = some p by convert o] at o'
    rw [if_pos (List.mem_map.2 ⟨_, lookup_mem o', rfl⟩)]
    exact .ret ⟨sh, rfl, j, h.put (fun _ _ => id) o'⟩
  · next o =>
    rw [show l.find? (·.1 = (i, false)) = none by convert o] at o'
    rw [if_neg fun m => by obtain ⟨x, m, u⟩ := List.mem_map.1 m; exact lookup_none o' x m u]
    refine .draw fun n => .ret ⟨_, rfl, ⟨j.1.new i n, j.2⟩, h.put (fun c b u => ?_) ?_⟩
    · rw [List.lookup_append, u]; rfl
    · rw [List.lookup_append, show sh.lookup i.val = none from o']; simp
variable (k : Kit G)
theorem six_fall (v : Sound s) (len : s.names.length ≤ M) (fx : Fx s f hs) (j : Both l T sh T') (h : Party G) :
    Coup (νB M) νL ((fallS s h).serve (svc s) l) T (cells ((up s sh f).fall h [] [])) T'
      fun y U y' U' => y.1.1 = y'.1 ∧ ∃ sh', Stands s y.1.2.1 sh' (hs ++ y.1.2.2) y'.2 ∧ Both y.2 U sh' U' := by
  unfold fallS HiddenStore.fall
  simp only [serve_seq, cells_bind]
  refine Coup.bind (coup_fold (fun _ y U t U' => y.2 = l ∧ U = T ∧ U' = T' ∧ Stands s y.1 sh hs t) _ ?_ [] (opening s h, l) T _ T'
    ⟨rfl, rfl, rfl, ⟨_, rfl, fun p => by simpa [HiddenStore.stated, opening] using fx p⟩, kin_opening s h, rfl⟩) ?_
  · rintro - e ⟨s', _⟩ _ _ _ - ⟨rfl, rfl, rfl, ⟨f', rfl, fx'⟩, kin, nm⟩
    unfold pairUp
    by_cases c : e.1.1 ∈ s'.shownPairs.map (·.1)
    · erw [if_pos c, if_pos c]; exact .ret ⟨rfl, rfl, rfl, ⟨f', rfl, fx'⟩, kin, nm⟩
    · erw [if_neg c, if_neg c]
      exact .draw fun b => .ret ⟨rfl, rfl, rfl, ⟨_, rfl, fx'.put (fun r => absurd r.1 (by simp)) rfl⟩, kin.trans (kin_pair ..), nm⟩
  rintro ⟨s₂, l₁⟩ _ _ _ ⟨rfl, rfl, rfl, ⟨f₂, rfl, fx₂⟩, kin₂, nm₂⟩
  refine Coup.bind (coup_fold (fun done y U t U' => ∃ sh', t = up s₂ sh' f₂ ∧ Both y.2 U sh' U' ∧ Holds done y.1 sh') (s.naming h) ?_ [] ([], l₁) _ _ _
    ⟨sh, rfl, j, nofun, nofun⟩) ?_
  · rintro done c ⟨D, l'⟩ U _ U' m ⟨sh', rfl, j', hd⟩
    exact six_show j' ((v.naming h c m).trans_le len) hd s₂ f₂
  rintro ⟨D, l'⟩ U _ U' ⟨sh', rfl, j', hd⟩
  rw [List.nil_append] at hd
  have item {e : ℕ ⊕ Bytes} (m : e ∈ (s.unopened h).flatMap (·.1.items) ++ ownedBy s.names s.namesOf h) : bytesBy sh' e = bytesBy D e :=
    hd.bytes fun c u => List.mem_append_right _ (List.mem_filterMap.2 ⟨e, m, by rw [u]; rfl⟩)
  have runs : ((s.made.filter (·.1.1 ∈ s.falling h)).map fun x => (((1, x.1.1, label "run", x.1.2), .head (bytesBy sh' (.inl x.2)), 0) : Place × Stated × ℕ)) =
      (headsOf s D h).map runEntry := by
    rw [headsOf, List.map_map]
    refine List.map_congr_left fun x m => ?_
    rw [hd.bytes fun c u => List.mem_append_left _ (List.mem_map.2 ⟨x, m, by cases u; rfl⟩)]; rfl
  refine Coup.bind (coup_fold (fun _ y W t W' => y.2 = l' ∧ W = U ∧ W' = U' ∧ Stands s y.1 sh' (hs ++ headsOf s D h) t) (s.unopened h) ?_ [] (s₂, l') U _ U'
    ⟨rfl, rfl, rfl, ⟨_, rfl, (congrArg (fun z => Fx s₂ (f₂ ++ z) _) runs).mpr (fx₂.runs _)⟩, kin₂, nm₂⟩) ?_
  · rintro - x ⟨s', _⟩ _ _ _ m ⟨rfl, rfl, rfl, ⟨f', rfl, fx'⟩, kin, nm⟩
    have e : x.1.items.flatMap (up s' sh' f').nameBytes = x.1.items.flatMap (bytesBy D) :=
      List.flatMap_congr fun e u => item (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, m, u⟩))
    rw [e]
    refine .draw fun b => .ret ⟨rfl, rfl, rfl, ⟨_, rfl, fx'.put (fun r => absurd r.1 (by simp)) rfl⟩,
      ⟨kin.names, kin.made, kin.shown, fun d ⟨y, u, w⟩ => ?_, fun u p q => (List.mem_append.1 q).elim (kin.plain u p) fun q => ?_⟩, nm⟩
    · exact (List.mem_or_eq_of_mem_set u).elim (fun u => kin.items d ⟨y, u, w⟩) fun e =>
        ⟨x.1, List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1, by rw [e] at w; exact w⟩
    · rw [List.mem_singleton.1 q]; exact ⟨.inr rfl, _, rfl⟩
  rintro ⟨s₃, _⟩ _ _ _ ⟨rfl, rfl, rfl, ⟨f₃, rfl, fx₃⟩, kin₃, nm₃⟩
  refine .ret ⟨?_, sh', ⟨⟨f₃, rfl, fx₃⟩, kin₃, nm₃⟩, j'⟩
  show s₃.leak h _ = s₃.leak h ((ownedBy s₃.names s₃.namesOf h).map (bytesBy sh'))
  rw [kin₃.names, nm₃]
  exact congrArg _ (List.map_congr_left fun e m => (item (List.mem_append_right _ m)).symm)
def Six (M m : ℕ) (τ : ((HiddenStore G × Log) × Heads) × List (Hd M × Common.Dig)) (T : Tab (BA M)) (σ : HiddenStore G × Log) (T' : Tab LA) : Prop :=
  ∃ sh f, σ = (up τ.1.1.1 sh f, τ.1.1.2) ∧ Fx τ.1.1.1 f τ.1.2 ∧ Sound τ.1.1.1 ∧ τ.1.1.1.names.length + m ≤ M ∧ Both τ.2 T sh T'
theorem six_step (x : SecretCall G) (m τ T σ T') (h : Six M (m + (!Sec.isOra x).toNat) τ T σ T') :
    Coup (νB M) νL (Law.nest (host false k) (late M) x τ) T (noted k (level k 6) x σ) T' fun y U y' U' => y.1 = y'.1 ∧ Six M m y.2 U y'.2 U' := by
  obtain ⟨⟨⟨s, g⟩, hs⟩, l⟩ := τ
  obtain ⟨sh, f, rfl, fx, val, l1, j⟩ := h
  dsimp only at fx val l1 j
  by_cases hw : IsFall x
  · cases x <;> try exact hw.elim
    next h _ _ =>
    rw [noted, level, if_neg (by decide), Law.nest, host, serve_map, Functor.map_map, serve_via]
    refine .map ((six_fall val (by omega) fx j h).mono ?_)
    rintro ⟨⟨v, s', H⟩, l'⟩ U ⟨v', _⟩ U' ⟨rfl, sh', ⟨⟨f', rfl, fx'⟩, kin, -⟩, j'⟩
    exact ⟨rfl, sh', f', rfl, fx', kin.sound val, by have := kin.names; dsimp only at *; rw [this]; omega, j'⟩
  rw [Law.nest, host_rest false k hw, rest, serve_map, Functor.map_map]
  cases o : op s x with
  | some p =>
    have o' : op (up s sh f) x = some p := by cases x <;> exact o
    rw [Option.elim_some, noted, level_six k _ o' (fx.unnamed val.plain), serve_map, serve_via, Functor.map_map, Functor.map_map]
    refine .map ((coup_serve Both (fun y _ U _ U' ok j => six_svc fx val.plain sh y ok j)
      ((under_op s o val.valid).mono fun y u => by cases y <;> first | trivial | exact lt_of_lt_of_le u (by omega)) l T sh T' j).mono ?_)
    rintro ⟨v, l'⟩ U ⟨v', sh'⟩ U' ⟨rfl, j'⟩
    exact ⟨rfl, sh', f, by rw [note_op k o'], fx, val, by dsimp only; omega, j'⟩
  | none =>
    have msg : Sec.isOra x = true → Leaves (fun r => r.2 = s) (level k 5 s x) := fun a => by
      cases x <;> first | exact leaves_map _ fun _ => rfl | cases a
    rw [Option.elim_none, noted, noted, level_rest k fx val.plain o hw, Hop.via_map, side, Hop.via_map, serve_map, Functor.map_map, Functor.map_map]
    have c' := six_side (l := l) j.2 (only_lift (hs := hs) (free_level k val.plain o hw))
    refine .map ?_
    by_cases a : Sec.isOra x
    · refine (c'.leavesAt' (leaves_via _ (msg a))).mono ?_
      rintro ⟨⟨v, s'⟩, _⟩ U _ U' ⟨n, rfl, rfl, j'⟩
      cases n
      exact ⟨rfl, sh, f, by rw [note_shown], fx, val, by dsimp only at *; omega, j.1, j'⟩
    · refine (c'.leavesAt' (leaves_via _ (next_level k s o hw))).mono ?_
      rintro ⟨⟨v, s'⟩, _⟩ U _ U' ⟨n, rfl, rfl, j'⟩
      have := (val.next n).2
      simp only [a, Bool.not_false, Bool.toNat_true] at l1
      exact ⟨rfl, sh, f, by rw [note_shown], fun p => (fx p).trans (by rw [show s'.fixed = s.fixed from n.2.1.1]), (val.next n).1,
        by dsimp only at *; omega, j.1, j'⟩
theorem le_six (C : Caller G) {N : ℕ} (hN : Sends Sec.isOra C N) (l : N ≤ M) :
    (Keyed.late (may M) fun _ : Rest => unif Stream).chance ((layer M false k).run C) ≤ (lvl k 6).chance C := by
  have e : Keyed.late (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) [] (Key.lateCall (may M)) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [Key.lateCall, Key.shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, Hop.box, comp_on]
  refine on_le_count Sec.isOra N (Six M) (.draw fun x => .ret ⟨rfl, [], [], rfl, fun p => by simp, sound_first x,
    by simpa, ⟨fun _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun _ h => (by cases h)⟩, ?_⟩)
    (six_step k) (fun b m τ U σ U' h => ?_) hN
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨sh, f, rfl, -⟩ := h
    exact le_of_eq (congrArg (fun c => (PMF.pure c : PMF Bool) true) (by simp [Log.verdict, Log.Fine]))
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
