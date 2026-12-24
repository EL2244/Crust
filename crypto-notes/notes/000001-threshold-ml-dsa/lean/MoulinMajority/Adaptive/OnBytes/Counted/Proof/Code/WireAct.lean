-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireAct`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireReply
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireTask
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (steps)
namespace Wire
export MoulinMajority.Counted.Programs.Wire (encodeLong_made)
end Wire
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {X Y Z : Type} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n n' n'' β π : ℕ} {l : Link G} {s : Wires G}

theorem wSum {δ φ} {S S' : Cost.Rep (Wires G)} {r : Cost.Rep X} {r' : Cost.Rep Y} {r'' : Cost.Rep Z} {o : X ⊕ Y} (f : X ⊕ Y → W G Z) (h : Ev E v o (either r r') c n)
    (h' : ∀ z : Held r, Wt E δ β φ (pair v z.w) S (f (.inl z.a)) r'' S' c' n') (h'' : ∀ z : Held r', Wt E δ β φ (pair v z.w) S (f (.inr z.a)) r'' S' c'' n'') :
    Wt E δ β φ v S (f o) r'' S' (onTag' c c' c'') (n + max n' n'' + 21) := St.caseSum (fun o => steps (f o)) h h' h''
theorem wWider {δ φ} {S S' : Cost.Rep (Wires G)} {p : W G Bytes} (e : a ≤ b) (h : Wt E δ β φ v S p (sized a) S' c n) : Wt E δ β φ v S p (sized b) S' c n :=
  wMono h (fun _ _ => sized_le e) fun _ _ => id
abbrev Moves (k : Kit G) (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → ByteMove G) (P : Poly) : Prop := Made s fun g => ∀ E β π [Lends E G k β π] δ φ j x w,
  r β x w → j < 2 ^ 290 → Wt E δ β φ w (wires k β j) (act k (f x)) out (wires k β (j + 1)) g (P.at β π φ)
abbrev MovesAhead (k : Kit G) (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → ByteMove G) (P : Poly) : Prop := Made s fun g => ∀ E β π [Lends E G k β π] δ φ j x w,
  r β x w → j < 2 ^ 290 → Wt E δ β φ w (wires k β j) (act k (f x)) out (wires k β (j + 1)) g (P.at β π φ + φ.show + φ.ahead)
abbrev MovesShow (k : Kit G) (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → ByteMove G) (P : Poly) : Prop := Made s fun g => ∀ E β π [Lends E G k β π] δ φ j x w,
  r β x w → j < 2 ^ 290 → Wt E δ β φ w (wires k β j) (act k (f x)) out (wires k β (j + 1)) g (P.at β π φ + φ.show)
def slot (d : Bytes) (p : ℕ) : Bytes := (d.drop (3 + 1568 * p)).take 1568
instance {d : Bytes} {r} [h : Ev E v ((d.drop (3 + 1568 * i)).take 1568) r c m] : Ev E v (slot d i) r c m := h
theorem roster_eq (ρ : ℕ) (d : Bytes) : act k (.committee ρ d) = MonadState.get >>= fun s => Hash "cohort" [d] >>= fun y => need'
    (d.take 3 = [.ofNat 256 (G.threshold ρ), .ofNat 256 #(G.members ρ), .ofNat 256 (Up.most (G.params ρ) + 65)] ∧ d.length = 3 + 1568 * #(G.members ρ) + 96 ∧
      ((List.range #(G.members ρ)).map fun p => slot d p).Nodup ∧ ¬ y ∈ s.barred ∧ (datas s.committees ρ = none ∧ ¬ d ∈ s.committees.map (·.2.1)) ∧ ∀ j ∈ G.members ρ,
        (j ∈ s.fallen ∧ standing k s.pk s.fallen (slot d (G.point j - 1)) = 0) ∨ (¬ j ∈ s.fallen ∧ slot d (G.point j - 1) = s.pk (k.host j))) >>= fun _ =>
    set { s with committees := (ρ, d, y) :: s.committees } >>= fun _ => pure [] := by
  simp only [act]
  refine congrArg _ (funext fun s => congrArg _ (funext fun y => congrArg (need' · >>= _) (propext ?_)))
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (forall₂_congr fun j _ => ?_)))))
  · simp only [datas, Option.map_eq_none_iff, List.lookup_eq_none_iff, List.mem_map, not_exists, not_and, forall_and, bne_iff_ne]
    exact and_congr (forall₂_congr fun _ _ => ne_comm) Iff.rfl
  · split_ifs with e <;> simp [e, slot, standing, filter_eq_empty_iff, eq_comm (a := s.pk _)]
instance {y} [h : Ev E v s (held k β) c m] [h' : Ev E v y (sized b) c' m'] : Ev E v (standing k s.pk s.fallen y) cnt
    (ap .get (.comp (placeCode 1) c) c') (m + 4 + m' + 1 + 2 * b + 1) := evRead inferInstance h'
instance : Adaptive.Code.Reach β β := ⟨le_rfl⟩
instance {x : Moulin.Proof.Class} [h : Ev E v x (sized a) c m] : Ev E v (Up.most x) (sized 9) (Adaptive.Code.byClass Up.most c) (m + 9 + 1) :=
  Adaptive.Code.evByClass _ h fun y => by cases y <;> decide
variable (k)
theorem roster_moves : Moves k (2 ^ 13) (fun β => Cost.both (sized (α := ℕ) β) (sized (α := Bytes) β)) (fun x => .committee x.1 x.2)
    ⟨5 * 2 ^ 26, 17 * 2 ^ 9, 0, 1286, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; rw [roster_eq]; apply wGet; intro s
      apply wNext (wHashes (bitsWide E (by decide +kernel))); intro y
      apply wNeed
      · have : Ev E (pair (pair w s.w) y.w) ((List.range #(G.members x.1)).map fun p => slot x.2 p).Nodup _ _ _ := Ev.nodup inferInstance
        exact Ev.wantCode
      intro _; apply wBind (wires k β (j + 1))
      · exact wSet 0 (fun _ _ u => by rw [u.2]; exact le_rfl) (((roster_makes k).call (x := (s.a, x.1, x.2, y.a)) Ev.want).as fun _ u => ⟨u, s.ok.2.mono (Nat.le_succ _)⟩)
      · exact fun _ => wPure (Ev.within Ev.wantCode (by decide))
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def barOf (s : Wires G) (y : Bytes ⊕ List Bytes) (x : Bytes) : List Bytes :=
  (y.elim (fun _ => [x]) fun p => [p.getD 3 [], p.getD 6 []]).filter fun z => homes s.committees z = none
def barring (k : Kit G) (s : Wires G) (h : Party G) (ct i j x lo hi : Bytes) (bar : List Bytes) : W G Bytes :=
  need' (k.host h = h ∧ ¬ bar = [] ∧ lo.length = 1568 ∧ hi.length = 1568 ∧ (ct = lo ∨ ct = hi)) >>= fun _ =>
    set { s with barred := bar ++ s.barred } >>= fun _ => down (.sec (.outside h ct [i, j, x, lo, hi]))
variable {k} in
theorem outside_eq (h : Party G) (ct : Bytes) (y : Bytes ⊕ List Bytes) (i j lo hi : Bytes) : act k (.outside h ct y i j lo hi) = MonadState.get >>= fun s =>
    y.elim (fun d => Hash "cohort" [d]) (fun p => down (.sec (.hash (encode [label "task"] ++ encode p)))) >>= fun x =>
    barring k s h ct i j x lo hi (barOf s y x) := by
  have (s : Wires G) (x) : barOf s y x = (y.elim (fun _ => [x]) fun p => [p.getD 3 [], p.getD 6 []]).filter (· ∉ s.committees.map (·.2.2)) := by
    unfold barOf; congr 1; funext z; simp only [homes, Option.map_eq_none_iff, List.find?_eq_none, List.mem_map, decide_eq_true_eq, not_exists, not_and]
  have e : Hash (G := G) "task" = fun p => down (.sec (.hash (encode [label "task"] ++ encode p))) := by
    funext p; rw [show encode [label "task"] ++ encode p = encode (label "task" :: p) by simp [encode]]; rfl
  rw [← e]; simp only [this]; rfl
theorem outside_moves : Moves k (2 ^ 14) (fun β => Cost.both (sized (α := Party G) β) (Cost.both (sized (α := Bytes) β) (Cost.both (sized (α := Bytes ⊕ List Bytes) β)
    (Cost.both (sized (α := Bytes) β) (Cost.both (sized (α := Bytes) β) (Cost.both (sized (α := Bytes) β) (sized (α := Bytes) β)))))))
    (fun x => .outside x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) ⟨33 * 2 ^ 24, 33 * 2 ^ 10, 0, 1, 0, 0, 2, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have := L.large.1
    apply wLe
    · beta_reduce; rw [outside_eq]; apply wGet; intro s
      apply wNext (r := dig)
      · apply wSum (fun y : Bytes ⊕ List Bytes => y.elim _ _) (r := sized β) (r' := sized β) (Ev.into' (Ev.want (r := sized β)))
        · exact fun z => wHashes (bitsWide E (by decide +kernel))
        · intro z
          have := (ev_snd (E := E) (v := pair w s.w) z.ok).comp fun u => encodeLong_made.spec E β _ u L.large.2.2
          exact wHash (Ev.within Ev.wantCode (bitsBig E (by decide +kernel)))
      intro y; apply wOnce (barring k s.a x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 y.a x.2.2.2.2.2.1 x.2.2.2.2.2.2) (r' := many (sized β) 2)
      · unfold barOf; exact (inferInstance : Ev E _ _ (many (sized _) _) _ _).as fun _ u => many_mono (fun _ _ => sized_le (by omega)) u u.1
      intro bar _; unfold barring; apply wNeed Ev.wantCode; intro g
      apply wBind (wires k β (j + 1))
      · exact wSet 0 (fun _ _ u => by rw [u.2]; exact le_rfl) (((bar_makes k).call (x := (s.a, bar.a)) Ev.want).as fun _ u => ⟨u, s.ok.2.mono (Nat.le_succ _)⟩)
      intro u
      have : Ev E (pair (pair (pair (pair w s.w) y.w) bar.w) u.w) x.2.2.2.2.2.1 (sized (2 ^ 14)) _ _ := evShort Ev.wantCode (by rw [g.2.2.1]; decide)
      have : Ev E (pair (pair (pair (pair w s.w) y.w) bar.w) u.w) x.2.2.2.2.2.2 (sized (2 ^ 14)) _ _ := evShort Ev.wantCode (by rw [g.2.2.2.1]; decide)
      apply wWider (a := 520) (by decide)
      apply wOutside
      exacts [Ev.want, evShort Ev.wantCode (by rcases g.2.2.2.2 with e | e <;> rw [e] <;> omega), evParts (bitsWide E (by decide +kernel))]
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem hedge_moves : Moves k (2 ^ 8) (fun β => Cost.both (sized (α := Bytes) β) (sized (α := ℕ) β)) (fun x => .hedge x.1 x.2) ⟨88, 2, 0, 0, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · simp only [act]; apply wNext (wHedge Ev.want Ev.want)
      exact fun _ => wPure (Ev.within Ev.wantCode (by decide))
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
theorem pin_ready {S : Cost.Rep (Wires G)} {δ φ} {p : W G X} {r : Cost.Rep X} (e : s.links[i]? = some l) (h : Wt E δ β φ v (ready k β j i l) p r S c m) :
    Wt E δ β φ v (pin (wires k β j) s) p r S c m := h.mono (fun _ _ u => ⟨u.1, by rw [u.2, e]; rfl⟩) (fun _ _ => id) (fun _ _ => id) le_rfl
theorem replied_eq (y z : Bytes) : act k (.reply i y z) = MonadState.get >>= fun s : Wires G => s.links[i]?.elim failure fun l => l.reply k i y z := by
  simp only [act]; congr 1; funext s; cases s.links[i]? <;> rfl
theorem stop_eq : act k (.abort i) = MonadState.get >>= fun s : Wires G => s.links[i]?.elim failure fun l => need' l.isOpen >>= fun _ =>
    modify (fun s => { s with links := s.links.set i { l with isOpen := false } }) >>= fun _ => down (.abort l) >>= fun o =>
      o.elim failure pure := by
  simp only [act]; congr 1; funext s; cases s.links[i]?; · rfl
  dsimp only [Option.elim]; congr 1; funext _; congr 1; funext _; congr 1; funext o; cases o <;> rfl
variable (k)
theorem reply_moves : MovesShow k (2 ^ 23 + 2 ^ 22 + 2 ^ 10) (fun β => Cost.both (sized (α := ℕ) β) (Cost.both (sized (α := Bytes) β) (sized (α := Bytes) β)))
    (fun x => .reply x.1 x.2.1 x.2.2) (replyCost.add ⟨2 ^ 8, 2, 0, 0, 0, 0, 0, 0⟩) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · rw [replied_eq]
      apply wGet; intro s; apply wElim inferInstance
      · exact fun _ => wFail
      intro l e; apply pin_ready e
      apply wFrom (y := (l.a, x)) (r' := Cost.both (wl β) (Cost.both (sized β) (Cost.both (sized β) (sized β)))) Ev.want
      exact fun u g => (reply_made k).spec E β π δ φ j _ u g (s.ok.2.2.1 _ (List.mem_of_getElem? e)).1 hj
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem stop_moves : Moves k (2 ^ 14) (fun β => sized (α := ℕ) β) (fun x => .abort x) ⟨37 * 2 ^ 18, 4, 0, 2, 1, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · rw [stop_eq]
      apply wGet; intro s; apply wElim inferInstance
      · exact fun _ => wFail
      intro l e; apply pin_ready e
      apply wNeed Ev.wantCode; intro _; apply wBind (ready k β j x l.a)
      · apply wModify 0 (pot_ready (by rfl)); intro z
        exact evSet z.ok rfl (s.ok.2.2.1 _ (List.mem_of_getElem? e)).1 (mkLink l.ok.2)
      intro u; apply wNext (wStop (evTrim Ev.want)); intro o
      apply wElim inferInstance
      exacts [fun _ => wFail, fun z _ => wPure (Ev.within Ev.wantCode (by decide))]
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
