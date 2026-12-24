import Rime.Mldsa87.Proof.Stamped.BoxCalls
import Rime.Mldsa87.Proof.Stamped.BoxFold
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g j : Table ρ W} {s : State ρ W} {a : Above ρ W} {t : BS ρ W}
  {G : Group (Gs ρ W)}
theorem Books.made (x : Books g s a t) (U : Under G s) {n : Fin W.qC} (hn : n.val = commits s.base.log) (i l) {k : Link ρ W} {notes}
    (count : commits (notes.map (i, ·) ++ s.base.log) = commits s.base.log + 1) (binds : ∀ S ct msg, .bind S ct msg ∉ notes) {K : Kept ρ W}
    (plans : K.book.plans = s.kept.book.plans) (opened : K.opened = s.kept.opened) (sent : K.sent = s.kept.sent)
    (signed : K.signed = s.kept.signed) {y} {body : Fin W.qC → Body ρ} (keep : ∀ m ≠ n, body m = t.body m)
    (link : ∀ z c, k.other = some (z, c) → (s.links (i, l)).other = some (z, c) ∨ z.n = n ∧ y = some (i, z.S) ∧ body n = z.body)
    {a' : Above ρ W} (ha : a'.sent = a.sent) :
    Books g (after s i l k notes K) a' { t with book := t.book.made n y, body := body } := by
  have ne {m h d} (e : (m, h, d) ∈ s.kept.book.made) : m ≠ n := fun q => (U.made _ _ _ e).1.ne (q ▸ hn)
  have old {p z c} (e : (s.links p).other = some (z, c)) : update t.book.toks n y z.n = some (p.1, z.S) ∧ body z.n = z.body := by
    have := ne (U.link p.1 p.2 z c e).1
    rw [update_of_ne this, keep _ this]; exact x.linked p z c e
  refine x.keep (fun _ => List.mem_append_right _) (fun h S ct msg m => (List.mem_append.1 m).resolve_left fun m => ?_) rfl plans
    sent (fun _ m => signed ▸ m) ha ⟨rfl, rfl, rfl, rfl⟩ ?_ (fun p z c e => ?_) (fun h z c m => ?_) (fun P hP h m m' e => ?_)
    (by simp only [after, signed]; exact x.asked)
  · obtain ⟨z, m, e⟩ := List.mem_map.1 m
    exact binds _ _ _ ((Prod.mk.inj e).2 ▸ m)
  · exact (congrArg (· + 1) x.next).trans count.symm
  · by_cases q : p = (i, l)
    · subst q; simp only [after, update_self] at e
      rcases link z c e with e | ⟨rfl, rfl, e⟩
      exacts [old e, ⟨update_self .., e⟩]
    · simp only [after, update_of_ne q] at e; exact old e
  · simp only [after, opened] at m
    exact (update_of_ne (ne (U.opened _ _ _ m).1) ..).trans (x.opened _ _ _ m)
  · obtain ⟨-, -, _, _, -, -, -, -, -, all⟩ := U.plans P hP
    exact update_of_ne (ne ((all h m).1 m' e)) ..
def took (K : Kept ρ W) (n : Fin W.qC) (i : Fin ρ.n) (d : Dig) : Kept ρ W := { K.note (.tok n) d with
  book := { K.book with made := (n, i, d) :: K.book.made }, met := K.met || decide (d ∈ K.seen) }
theorem sampled {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure _
attribute [local irreducible] shown offer in
theorem asked_commit (i l free u salt S) : Asked C' g j i l free (.commit u salt S) := by
  intro s a t G E k F F' live tie hG hE _ le
  obtain ⟨hA, -, -, loaded, U⟩ := live.tidy.named G hG
  obtain ⟨a', rfl⟩ : ∃ a' : Above ρ W, a = { a' with log := s.base.log } := ⟨a, by rw [← tie.log]⟩
  have off : (a'.links (i, l)).offer = (s.links (i, l)).offer := by rw [show a'.links _ = _ from tie.links _]; rfl
  simp only [step, request, off]
  by_cases h : commits s.base.log < W.qC ∧ (s.links (i, l)).offer = some u ∧ i ∈ S.1 ∧
    (roomOf s.base G.gid free).offer ∧ (roomOf s.base G.gid free).commit
  swap
  · rw [dif_neg h, dif_neg h]; exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.idle i l).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  have fr : t.book.fresh = some ⟨_, h.1⟩ :=
    (dif_pos (tie.books.next.trans_lt h.1)).trans (congrArg some (Fin.ext tie.books.next))
  have ok : i ∈ Box.honest S ∧ ∀ y ∉ W.C, (t.shares y).isSome :=
    ⟨mem_sdiff.2 ⟨h.2.2.1, live.tidy.honest i (by rw [hE]; rfl)⟩, fun y hy => by rw [(tie.shares y).1, Option.isSome_map]; exact loaded y hy⟩
  rw [dif_pos h, dif_pos h, ks_bind, ks_up, run_bind, run_box]
  simp only [Box.answer, fr, if_pos ok, fixed_map, sampled, PMF.bind_map, avg_bind]
  refine Share.avg_le_avg _ fun x _ => ?_
  cases x with
  | none =>
    refine (avg_pure ..).trans_le (le_trans (le _ _ _ _ fun _ => ?_) (Eq.ge (avg_pure ..)))
    refine tie.after i l (k := { s.links (i, l) with offer := none }) (k' := { a'.links (i, l) with offer := none })
      (by rw [show a'.links _ = _ from tie.links _]; rfl) [.commit] tie.book ?_
    exact tie.books.made U (by rfl) i l (by simp [commits]) (by simp) (by rfl) (by rfl) (by rfl) (by rfl) (by exact fun _ _ => rfl)
      (by exact fun _ _ => .inl) (by rfl)
  | some b =>
    obtain ⟨lg, e⟩ := ks_offer (g := g) (took s.kept ⟨_, h.1⟩ i (g (.tok ⟨_, h.1⟩)))
    simp only [comp_def, Option.elim]
    rw [run_then (run_below (z := .tok _) trivial), run_bind, run_sample, PMF.bind_map, avg_bind]
    show avg (fixed g ((offer (active true) >>= fun u' => pure (some (g (.tok ⟨_, h.1⟩), shown G.A b, u'),
      (⟨u', some (⟨⟨_, h.1⟩, u, S, b, 0, g (.tok ⟨_, h.1⟩), 0⟩, none)⟩ : Link ρ W),
      ([.offer, .commit] : List (Note (Gs ρ W)))) : KL ρ W _)
      (took s.kept ⟨_, h.1⟩ i (g (.tok ⟨_, h.1⟩))))) _ ≤ _
    rw [ks_bind, e, PMF.bind_map, avg_bind]
    refine Share.avg_le_avg _ fun r _ => (avg_pure ..).trans_le ?_
    simp only [comp_def]; rw [run_then (run_s _), run_pure, avg_pure, show shown t.A b = shown G.A b by rw [tie.A.2, hA]]
    refine le _ _ _ _ fun _ => ?_
    refine tie.after i l (k := ⟨_, some (⟨_, u, S, b, 0, _, 0⟩, none)⟩) rfl [.offer, .commit]
      (K := { took s.kept ⟨_, h.1⟩ i (g (.tok ⟨_, h.1⟩)) with log := lg r }) (by rw [show a'.book = _ from tie.book]; rfl) ?_
    exact tie.books.made U (by rfl) i l (by simp [commits]) (by simp) (by rfl) (by rfl) (by rfl) (by rfl) (by exact fun _ h => update_of_ne h ..)
      (by exact fun z c e => .inr ((Prod.mk.inj (Option.some.inj e)).1 ▸ ⟨rfl, rfl, update_self ..⟩)) (by rfl)

theorem new_digest (l : Live g true true s) (hG : G ∈ s.base.group) {K : Kept ρ W} (A : K.Apart) (sub : ∀ y ∈ s.kept.log, y ∈ K.log)
    {n D} (new : (Low.dig n, D) ∈ K.log) (hn : n ∉ s.kept.book.plans.map (·.n)) {i x b e} (m : (i, x, b, e) ∈ s.kept.signed) :
    D ≠ e.D := by
  rintro rfl
  rcases ((l.sound G hG).signed _ _ _ _ m).2.1 with ⟨P, hP, -, q⟩ | ⟨q, -⟩
  · have := A _ new _ (sub _ ((l.tidy.named G hG).2.2.2.2.plans P hP).1) q.symm
    exact hn (List.mem_map.2 ⟨P, hP, (Low.dig.inj this).symm⟩)
  · cases A _ new _ (sub _ q) rfl
theorem Books.bound (x : Books g s a t) (i l) {z z' : Tok ρ W} {c c'} (e : (s.links (i, l)).other = some (z, c)) (n : z'.n = z.n)
    (S : z'.S = z.S) (body : z'.body = z.body) {off} {K : Kept ρ W} (plans : K.book.plans = s.kept.book.plans)
    (opened : K.opened = (i, z', c') :: s.kept.opened) (sent : K.sent = s.kept.sent) (signed : K.signed = s.kept.signed)
    {a' : Above ρ W} (ha : a'.sent = a.sent) : Books g (after s i l ⟨off, some (z', some c')⟩ [] K) a' t := by
  have mine : t.book.toks z'.n = some (i, z'.S) ∧ t.body z'.n = z'.body := by rw [n, S, body]; exact x.linked _ _ _ e
  refine x.keep (fun _ => id) (fun _ _ _ _ => id) rfl plans sent (fun _ m => signed ▸ m) ha ⟨rfl, rfl, rfl, rfl⟩ x.next
    (fun p y d q => ?_) (fun h y d m => ?_) (fun _ _ _ _ _ _ => rfl) (by simp only [after, signed]; exact x.asked)
  · by_cases w : p = (i, l)
    · subst w; simp only [after, update_self] at q; cases q; exact mine
    · simp only [after, update_of_ne w] at q; exact x.linked _ _ _ q
  · simp only [after, opened] at m
    rcases List.mem_cons.1 m with m | m
    · cases m; exact mine.1
    · exact x.opened _ _ _ m
theorem Books.planned (x : Books g s a t) {P : Plan ρ W} {i} (tk : t.book.toks P.n = some (i, P.S)) (own : P.slot i = .inl P.n)
    (hn : P.n ∉ s.kept.book.plans.map (·.n)) (new : ∀ h y b e, (h, y, b, e) ∈ s.kept.signed → P.D ≠ e.D) :
    Books g { s with kept := s.kept.planned G P } a { t with book := { t.book with slots := update t.book.slots P.n (some
      ⟨P.S, partsOf P.batch.total, fun h => if h = i then some P.n else (P.slot h).getLeft?.filter (t.book.toks · = some (h, P.S))⟩) } } := by
  have under {h y b e} (m : (h, y, b, e) ∈ s.kept.signed) : (s.kept.planned G P).book.under e.D = s.kept.book.under e.D :=
    List.find?_cons_of_neg (by simpa using new _ _ _ _ m)
  refine { x with slots := fun P' hP => ?_, only := fun n h => ?_, said := fun n c f e => ?_ }
  · rcases List.mem_cons.1 hP with rfl | hP
    · refine ⟨_, update_self .., rfl, rfl, fun h _ => ?_⟩
      dsimp only; split_ifs with q
      · subst q; simp [own, tk, Option.filter]
      · rfl
    · have : P'.n ≠ P.n := fun q => hn (List.mem_map.2 ⟨P', hP, q⟩)
      simp only [update_of_ne this, Option.mem_def]; exact x.slots P' hP
  · by_cases q : n = P.n
    · exact q ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (x.only n (by simpa only [update_of_ne q] using h))
  · obtain ⟨h, y, b, e, m, p, q, r⟩ := x.said n c f e
    exact ⟨h, y, b, e, m, p, by unfold nameOf at q ⊢; rwa [under m],
      r.more (fun _ => id) rfl (under m) (fun _ => rfl) (fun _ => rfl) rfl⟩
theorem avg_two {α β : Type} (p : PMF α) (q : PMF β) {F F' : α → β → ℝ≥0∞} (h : ∀ x y, F x y ≤ F' x y) :
    avg p (fun x => avg q (F x)) ≤ avg p fun x => avg q (F' x) :=
  Share.avg_le_avg _ fun x _ => Share.avg_le_avg _ fun y _ => h x y
theorem bound_bodiless (b : Book ρ W) (gid i) (z : Tok ρ W) (sd pad) :
    b.bound gid i { bodiless z with sd := sd, pad := pad } = b.bound gid i { z with sd := sd, pad := pad } := rfl
theorem bound_plans (b : Book ρ W) (gid i z) : (b.bound gid i z).plans = b.plans := rfl
theorem run_discard {α : Type} (p : U ρ W α) : run C' g j (discard p) t = (run C' g j p t).map fun r => ((), r.2) :=
  run_map (fun _ => ()) p
attribute [local irreducible] Book.bound in
theorem asked_bind (i l free u cms total) : Asked C' g j i l free (.bind u cms total) := by
  intro s a t G E k F F' live tie hG hE _ le
  have idle := (le (none, []) _ _ _ fun _ => tie.idle i l)
  have lk := tie.links (i, l)
  rcases e : s.links (i, l) with ⟨off, _ | ⟨z, _ | c⟩⟩ <;> rw [e] at lk idle <;> rw [lk] at idle ⊢ <;>
    simp only [step, request, strip, Option.map] at idle ⊢
  · exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  swap
  · exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  have e' : (s.links (i, l)).other = some (z, none) := by rw [e]
  by_cases hu : z.u = u
  swap
  · rw [if_neg hu, if_neg (show ¬ (bodiless z).u = u from hu)]; exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  rw [if_pos hu, if_pos (show (bodiless z).u = u from hu)]
  by_cases hc : cms i = z.cm
  swap
  · rw [if_neg hc, if_neg (show ¬ cms i = (bodiless z).cm from hc)]
    exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.more i l (k := ⟨off, none⟩) (k' := ⟨off, none⟩) rfl (by simp) [] (by simp)
      rfl rfl rfl (fun _ => id) tie.books.asked).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  rw [if_pos hc, if_pos (show cms i = (bodiless z).cm from hc), ks_bind, tie.book]
  have left (K : Kept ρ W) (X) : avg (fixed g ((do
      let v ← up ((active true).shown (G.gid, i) z (← get).book); let b := { z with sd := v.1, pad := v.2 }
      modify fun K => { K with book := K.book.bound G.gid i b, opened := (i, b, ⟨cms, total⟩) :: K.opened }
      pure (some v.1, (⟨off, some (b, some ⟨cms, total⟩)⟩ : Link ρ W), ([] : List (Note (Gs ρ W)))) : KL ρ W _) K)) X =
      avg (unif Seed) fun sd => avg (unif Dig) fun pad => let b := { z with sd := sd, pad := pad }
        X ((some sd, ⟨off, some (b, some ⟨cms, total⟩)⟩, []),
          { K with book := K.book.bound G.gid i b, opened := (i, b, ⟨cms, total⟩) :: K.opened }) := by
    have sh : fixed g ((active true).shown (G.gid, i) z K.book) = (unif Seed).bind fun sd => (unif Dig).map (sd, ·) :=
      (fixed_bind g (sample _) _).trans (by simp only [sampled, fixed_map])
    rw [ks_bind]
    show avg ((PMF.pure (K, K)).bind _) _ = _
    rw [PMF.pure_bind, ks_bind, ks_up, sh]
    simp only [mean_bind, mean_map]
    exact congrArg _ (funext fun sd => congrArg _ (funext fun pad => avg_pure ..))
  have right (b : Book ρ W) (t : BS ρ W) (X) : avg (run C' g j (do
      let sd ← sample (unif Seed); let y := { bodiless z with sd := sd, pad := ← sample (unif Dig) }
      pure ((some sd, (⟨off, some (y, some ⟨cms, total⟩)⟩ : Link ρ W), ([] : List (Note (Gs ρ W)))),
        ({ a with book := b.bound G.gid i y } : Above ρ W))) t) X =
      avg (unif Seed) fun sd => avg (unif Dig) fun pad => let y := { bodiless z with sd := sd, pad := pad }
        X (((some sd, ⟨off, some (y, some ⟨cms, total⟩)⟩, []), { a with book := b.bound G.gid i y }), t) := by
    simp only [run_bind, run_sample, run_pure, mean_bind, mean_map, avg_pure]
  by_cases ho : s.kept.book.Opens i z
  swap
  · have : fixed g ((active true).plan G i z ⟨cms, total⟩ s.kept) = .pure ((), s.kept) := by
      show fixed g (planning ..) = _; rw [planning, if_neg ho]; rfl
    rw [this, if_neg (show ¬ s.kept.book.Opens i (bodiless z) from ho), run_then (run_pure _), PMF.pure_bind, left, right]
    refine avg_two _ _ fun sd pad => le _ _ _ _ fun _ => ?_
    refine tie.after i l (by rfl) [] (by exact bound_bodiless ..) ?_
    exact tie.books.bound i l e' (by rfl) (by rfl) (by rfl) (by exact bound_plans ..) (by rfl) (by rfl) (by rfl) (by rfl)
  let P : Plan ρ W := ⟨z.n, z.S, ⟨cms, total⟩, slotsAt g s.kept.book G.gid i z cms,
    B.take 64 (hashAt g true true s.kept.book G.pk.encode), g (.dig z.n)⟩
  have tk := (tie.books.linked _ _ _ e').1
  have free : t.book.slots z.n = none := Option.not_isSome_iff_eq_none.1 fun h => ho.2 (tie.books.only _ h)
  have : fixed g ((active true).plan G i z ⟨cms, total⟩ s.kept) = .pure ((), s.kept.planned G P) := by
    show fixed g (planning ..) = _
    rw [planning, if_pos ho, fixed_bind, fixed_eval g (noDraw_hashes noDraw_call ..), PMF.pure_bind, fixed_bind,
      fixed_eval g (noDraw_slots noDraw_call ..), PMF.pure_bind, eval_slots]
    rfl
  rw [this, if_pos (show s.kept.book.Opens i (bodiless z) from ho), run_then (run_hashes ..), run_then (run_slots ..),
    run_then (run_below (z := .dig _) trivial), run_bind, run_discard, run_box]
  simp only [Box.answer, Box.Book.activate, show (bodiless z).n = z.n from rfl, tk, if_pos (And.intro ho.1 free), fixed_pure,
    PMF.pure_map, PMF.pure_bind]
  rw [run_then (run_pure _), left]
  refine le_of_le_of_eq ?_ (right _ _ _).symm
  refine avg_two _ _ fun sd pad => le _ _ _ _ fun lv => ?_
  have b := tie.books.planned (G := G) (P := P) tk (if_pos rfl) ho.2 fun h y b e m =>
    new_digest live hG lv.good.1 (fun y m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) List.mem_cons_self ho.2 m
  refine tie.after i l (by rfl) [] (by exact bound_bodiless ..) ?_
  exact b.bound i l e' (by rfl) (by rfl) (by rfl) (by exact bound_plans ..) (by rfl) (by rfl) (by rfl) (by rfl)
end Rime.Mldsa87.Share.Over
