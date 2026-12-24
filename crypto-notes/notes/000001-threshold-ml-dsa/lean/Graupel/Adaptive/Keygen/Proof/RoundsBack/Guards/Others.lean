import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.OthersCalls
/-! # Part (b) on real messages, the points and the commitment of h: a fall -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Wire.Guard (keyAt coinCell dealing_dealt shown_mono error_zero)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {n : ℕ} {x x' x'' : Ground Λ U} {z z' z'' : Tables Λ U} {j : Party}

/-! ## Equal writes -/
/-- The cells of stored keys and of coin keys. -/
def Keying : Secret Λ → Prop | .inl (_, _, _, .stored _) | .inr (.coinKey ..) => True | _ => False
/-- The program writes such cells and does nothing else. -/
def Writes {α : Type} : Lower Λ T N F α → Prop
  | .ret _ => True
  | .ask (.inr (.write (.inr c) _)) k => Keying c ∧ ∀ u, Writes (k u)
  | _ => False
theorem Writes.bind {α β : Type} {p : Lower Λ T N F α} {f : α → Lower Λ T N F β} (i : Writes p) (i' : ∀ u, Writes (f u)) : Writes (p >>= f) := by
  show Writes (p.bind f)
  induction p with
  | ret u => exact i' u
  | draw l k ih => exact i
  | ask c k ih =>
    rcases c with c | (_ | ⟨c | c, _⟩ | _ | _)
    exacts [i, i, i, ⟨i.1, fun u => ih u (i.2 u)⟩, i, i]
theorem Writes.each {α : Type} : ∀ {n : ℕ} {f : Fin n → Lower Λ T N F α}, (∀ j, Writes (f j)) → Writes (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, i => (i 0).bind fun _ => (Writes.each fun j => i j.succ).bind fun _ => trivial
/-- Only such cells change, and they change to equal values. -/
structure Wrote (x x' : Ground Λ U) (z z' : Tables Λ U) : Prop where
  left : x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧ x'.2.2.2 = x.2.2.2
  right : z'.2 = z.2 ∧ ∀ c, z'.1 (.inl c) = z.1 (.inl c)
  cells : ∀ c, x'.2.2.1 c = x.2.2.1 c ∧ z'.1 (.inr c) = z.1 (.inr c) ∨ Keying c ∧ z'.1 (.inr c) = x'.2.2.1 c
theorem Wrote.trans (g : Wrote x x' z z') (g' : Wrote x' x'' z' z'') : Wrote x x'' z z'' := by
  refine ⟨⟨g'.left.1.trans g.left.1, g'.left.2.1.trans g.left.2.1, g'.left.2.2.trans g.left.2.2⟩,
    ⟨g'.right.1.trans g.right.1, fun c => (g'.right.2 c).trans (g.right.2 c)⟩, fun c => ?_⟩
  rcases g.cells c with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases g'.cells c with ⟨a', b'⟩ | m
  exacts [.inl ⟨a'.trans a, b'.trans b⟩, .inr m, .inr ⟨a, b'.trans (b.trans a'.symm)⟩, .inr m]
theorem writes_same {α : Type} {p : Lower Λ T N F α} (w : Writes p) (x : Ground Λ U) (z : Tables Λ U) :
    Exact (fun r r' => Wrote x r.2 z r'.2) (lawWith (pieces h U e S) (p.via down) x) (lawWith (sheets U) p z) := by
  induction p generalizing x z with
  | ret u => exact .pure ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
  | draw l k ih => exact w.elim
  | ask c k ih =>
    rcases c with c | (_ | ⟨c | c, u⟩ | _ | _) <;> try exact w.elim
    have one : Exact (fun r r' => Wrote x r.2 z r'.2) (pieces h U e S (.inr (.inr (.write c u))) x) (sheets U (.inr (.write (.inr c) u)) z) := by
      rw [pieces_write, sheets_write]
      refine .pure ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, fun _ => put_ne (f := z.1) Sum.inl_ne_inr⟩, fun c' => ?_⟩
      by_cases m : c' = c
      · subst m; exact .inr ⟨w.1, (put_self z.1 ..).trans (put_self x.2.2.1 ..).symm⟩
      · exact .inl ⟨put_ne (f := x.2.2.1) m, put_ne (f := z.1) fun l => m (Sum.inr.inj l)⟩
    exact one.bind fun r _ r' _ g => (ih () (w.2 ()) r.2 r'.2).imp fun _ _ _ _ g' => g.trans g'

/-! ## The writes at a fall -/
variable (e) in
/-- The writes of stored keys and of the coin key. -/
def keying (k : Wire.Desk Λ) (j : Party) (s : RQ) (K : Party → Key) : Lower Λ T N F Unit :=
  (if k.handle.isSome then (fun _ => ()) <$> each 128 fun i => if i ∈ honest N k.fallen ∧ i ≠ j then
    note (.write (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) (keyAt e j K i)) else pure () else pure ()) >>= fun _ =>
  if (k.seats j).round = 32 then note (.write (.inr (.inr (coinCell k j s K))) ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j))
  else pure ()
theorem writes_keying (s K) : Writes (keying e k j s K : Lower Λ T N F Unit) := by
  refine Writes.bind ?_ fun _ => ?_ <;> split_ifs
  · refine Writes.bind (.each fun i => ?_) fun _ => trivial
    split_ifs
    · exact ⟨by unfold Vault.cell turned; split_ifs <;> trivial, fun _ => trivial⟩
    · trivial
  exacts [trivial, ⟨trivial, fun _ => trivial⟩, trivial]
theorem shows_right (s K) : (k.shows T N h e j (k.vault.given j) s K : Lower Λ T N F Unit) =
    (if k.dealt then note (.write (.inr (.inl (dealCell T N h k j))) (dealValue T N h e k j)) else pure ()) >>= fun _ => keying e k j s K := by
  let f (u : Keygen.Links.Use Λ.Name Λ.Hist) (x : Point) : Lower Λ T N F Unit :=
    note (.write (.inr (.inl ((Wire.Guard.names k h j, min h j, max h j), h, j, u))) ((e.dealt j).1, x, (e.dealt j).2.2))
  have c : (note (.write (.inr (.inl (dealCell T N h k j))) (dealValue T N h e k j)) : Lower Λ T N F Unit) = if j ∈ follows T N h then
      f (.point (k.seats h).dealt.1 (k.seats h).dealt) (k.vault.given j)
      else f (.encrypt (k.seats h).dealt.1 (k.seats h).dealt) (e.sealed j - k.vault.given j) := by
    show f (ite _ _ _) (ite _ _ _) = _
    split_ifs <;> rfl
  rw [c]
  unfold Wire.Desk.shows keying
  dsimp only
  split_ifs <;> simp only [bind_map_left, pure_bind] <;> rfl
theorem shows_left (s K) : ((bare k).shows T N 0 e j 0 s K : Lower Λ T N F Unit) = keying e k j s K := by
  unfold Wire.Desk.shows keying
  dsimp only [bare]
  refine (if_neg Bool.false_ne_true).trans ?_
  by_cases a : k.handle.isSome = true
  · refine (if_pos a).trans ?_
    rw [if_pos a, bind_map_left]; rfl
  · refine (if_neg a).trans ?_
    rw [if_neg a, pure_bind]; rfl

/-! ## The relation after a fall -/
theorem keying_free {c : Λ.Paired Λ.Name Λ.Hist} {i} (m : Dealing h i c) : ¬ Keying (Λ := Λ) (.inl c) := by
  obtain ⟨_, _, _, _ | _ | _ | _ | _⟩ := c <;> first | exact m.elim | exact id
theorem Core.fall (c : Core h P e k B n x z) (hj : j ∈ honest N k.fallen) (ne : j ≠ h) {l : Low U}
    (grow : ∀ w u, fixed P x.1 w = some u → fixed P l w = some u) (down : U.fallen l.2 = insert j k.fallen) {t : Notes Λ}
    (deal : k.dealt → t (.inr (.inl (dealCell T N h k j))) = some (dealValue T N h e k j))
    (off : ∀ w, ¬ (k.dealt ∧ w = .inr (.inl (dealCell T N h k j))) → t w = z.1 w) (g : Wrote (l, x.2) x' (t, l) z') :
    Core h P e (Wire.Guard.fell k j) B n x' z' := by
  obtain ⟨lt, new⟩ := mem_honest.1 hj
  have o := c.order.gain grow; have r := c.cells
  have sub : k.fallen ⊆ insert j k.fallen := subset_insert ..
  have less {i} (m : i ∉ insert j k.fallen) : i ∉ k.fallen := mt (sub ·) m
  have fewer {i} (m : i ∈ honest N (insert j k.fallen)) : i ∈ honest N k.fallen := mem_honest.2 ((mem_honest.1 m).imp_right less)
  have stay {w} (m : ¬ Keying w) := (g.cells w).resolve_right fun q => m q.1
  obtain ⟨g₁, g₂, g₃⟩ := g.left
  dsimp only at g₁ g₂ g₃ stay
  refine ⟨g.right.1.trans g₁.symm, by rw [g₁]; exact down.symm, fun w => ?_, g₂ ▸ c.size, ?_, fun m i i' u s v w q => ?_, ?_, fun w m => ?_,
    fun i m w q u => ?_, fun i m => ⟨g₃ ▸ (r.deals i (less m)).1, fun w q => (stay (keying_free q)).1.trans ((r.deals i (less m)).2 w q)⟩,
    fun m i q => (r.given m i q).imp fun u v => ⟨(stay ?_).1.trans v.1, v.2⟩⟩
  · rw [g.right.2, g₂]; exact (off _ fun q => Sum.inl_ne_inr q.2).trans (c.hashes w)
  · rw [g₁]
    refine ⟨fun m => (mem_insert.1 m).elim ne.symm o.safe, o.me, o.range, o.blank, fun i => (o.out i).trans sub, fun i ι d w m => ?_, o.now,
      o.dealt, o.base, fun B' q => (o.within B' q).trans sub, o.early, o.idle, fun i i' u v => o.pact i i' u ?_⟩
    · have u := o.sent i ι d w m; exact ⟨u.range, u.name, u.view, u.back, u.dealt, u.vows⟩
    · cases B
      exacts [fewer v, v]
  · exact c.tags m i i' u s (less v) (less w) (by rwa [(stay id).1] at q)
  · rw [g₂]; exact ⟨c.prints.apart, c.prints.bound, c.prints.unvowed, c.prints.vowed, c.prints.stored⟩
  · rcases g.cells w with ⟨a, a'⟩ | ⟨-, a⟩
    swap
    · exact a.symm
    rw [a, a']
    dsimp only
    by_cases q : k.dealt ∧ w = .inl (dealCell T N h k j)
    · obtain ⟨q, rfl⟩ := q
      exact (((r.deals j new).2 _ dealing_dealt).trans (if_pos ⟨q, ⟨lt, ne⟩, rfl⟩)).trans (deal q).symm
    rw [off _ fun u => q ⟨u.1, Sum.inr.inj u.2⟩]
    by_cases old : Apart h k w
    swap
    · exact r.same w old
    rcases w with w | w
    · obtain ⟨i, v, u⟩ := old
      obtain rfl : i = j := by_contra fun s => m ⟨i, fun t => (mem_insert.1 t).elim s v, u⟩
      exact (((r.deals i new).2 w u).trans (if_neg fun s => q ⟨s.1, congrArg _ s.2.2⟩)).trans (r.blind i new w u (u.hidden o.safe new)).symm
    · cases w <;> exact (m old).elim
  · rw [(stay (keying_free q)).2, off _ fun s => ?_]
    · exact r.blind i (less m) w q (mt (shown_mono sub) u)
    · obtain rfl := Sum.inl.inj (Sum.inr.inj s.2)
      exact u (.inr ((Plays.pair_mem h j).2 (.inr (mem_insert_self ..))))
  · unfold dealCell turned
    dsimp only
    split_ifs <;> exact id
theorem keeps_fall (keep : Retains U) (j : Party) : Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.fall j)) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  dsimp only at c waits
  rw [error_zero, left_eq, right_eq, middle]
  by_cases u : N ≤ j.val ∨ j = h
  · have l : laid h loads P d b o e y (.inl (.fall j)) (B, bare k) = (pure (none, B, bare k) : Pieces Λ T N F _) := by
      simp only [laid, owned, acting]
      by_cases a : j = h
      · rw [if_pos a]; rfl
      · rw [if_neg a, if_pos (u.resolve_right a)]; rfl
    rw [l, if_pos u]
    exact still_tie _ c waits
  rw [if_neg u]
  rw [not_or] at u
  have none' (m) : (Stage.handing N o ⟨bare k, fun _ _ => none, m⟩ j : Lower Λ T N F Unit) = pure () := by
    unfold Stage.handing
    dsimp only
    split_ifs <;> rfl
  have l : laid h loads P d b o e y (.inl (.fall j)) (B, bare k) =
      call (R := Piece.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (.inl (.inl (.inl (.inl (.corrupt j))))) >>=
        (·.elim (pure (none, B, bare k)) fun g => (fun _ => (some (k.seats j, if (k.seats j).round = 32 then
          (Wire.trim N g.1, g.2.map (Wire.trim N)) else blank T N j), B, bare (Wire.Guard.fell k j))) <$>
          (keying e k j (Wire.trim N g.1).secrets.share (Wire.trim N g.1).secrets.keys : Lower Λ T N F Unit).via down) := by
    simp only [laid, owned, acting, if_neg u.1, if_neg u.2, none', pure_bind, shows_left, via_map, via_bind, _root_.map_bind]
    refine congrArg _ (funext fun g => ?_)
    cases g
    · rfl
    · simp only [Option.elim_some, via_bind, map_eq_pure_bind, LawfulMonad.bind_assoc]; rfl
  rw [l]
  refine Coupled.map (seq_exact (Rel := fun r r' => r.1 = r'.1 ∧ r.2.2 = x.2 ∧ r'.2 = (z.1, r.2.1) ∧
    (r.1, r.2.1) ∈ (Back.Gather.low U (.inl (.inl (.inl (.corrupt j)))) x.1).support) ?_ ?_)
  · rw [lawWith_call, pieces_deep]
    refine (lawWith_call (sheets U) (.inl (.inl (.inl (.inl (.corrupt j))))) z).symm ▸ ?_
    rw [sheets_deep, c.below]
    exact .same_map fun r m => ⟨rfl, rfl, rfl, m⟩
  rintro ⟨g, l', _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl, m⟩
  dsimp only at m ⊢
  have grow := low_grows (P := P) keep _ _ _ m
  rw [Back.Gather.low_left] at m
  obtain ⟨w, hw, q⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨iff, down⟩ := U.falls j _ w hw
  cases q
  rcases q : w.1 with _ | g <;> rw [q] at iff down
  · refine .pure ⟨rfl, ⟨rfl, rfl, c.fell.trans down.symm, c.hashes, c.size, c.order.gain grow, c.tags, c.prints, c.cells⟩, waits⟩
  have hj : j ∈ honest N k.fallen := mem_honest.2 ⟨not_le.1 u.1, c.fell ▸ (iff.1 rfl).1⟩
  have down' : U.fallen w.2 = insert j k.fallen := by rw [c.fell]; exact down
  simp only [Option.elim_some, shows_right, LawfulMonad.bind_assoc]
  have last {t : Notes Λ} (deal : k.dealt → t (.inr (.inl (dealCell T N h k j))) = some (dealValue T N h e k j))
      (off : ∀ w, ¬ (k.dealt ∧ w = .inr (.inl (dealCell T N h k j))) → t w = z.1 w) {α : Type} (a : α) (s K) :
      Exact (fun r r' => Kept h P e (n + 0) (r.1.1, r.1.2, r.2) (r'.1.1, r'.1.2, r'.2))
        (lawWith (pieces h U e S) ((fun _ => (a, B, bare (Wire.Guard.fell k j))) <$> (keying e k j s K : Lower Λ T N F Unit).via Guard.down)
          ((x.1.1, w.2), x.2)) (lawWith (sheets U) (keying e k j s K >>= fun _ => pure (a, Wire.Guard.fell k j)) (t, x.1.1, w.2)) := by
    rw [← map_eq_pure_bind]
    exact map_on ((writes_same (writes_keying s K) _ _).imp fun _ _ _ _ g => ⟨rfl, ⟨rfl, c.fall hj u.2 grow down' deal off g⟩, waits⟩)
  by_cases dealt : k.dealt
  · rw [if_pos dealt, lawWith_seq, note, lawWith_call, sheets_write, PMF.pure_bind]
    exact last (fun _ => put_self z.1 ..) (fun _ n => put_ne (f := z.1) fun q => n ⟨dealt, q⟩) _ _ _
  · rw [if_neg dealt, pure_bind]
    exact last (fun q => (dealt q).elim) (fun _ _ => rfl) _ _ _
theorem others : Others := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keep _ _ =>
  ⟨keeps_move keep, keeps_stream keep, keeps_hash, keeps_fall keep, keeps_look keep, keeps_seat, keeps_name⟩
end Graupel.Adaptive.Keygen.RoundsBack.Guard
