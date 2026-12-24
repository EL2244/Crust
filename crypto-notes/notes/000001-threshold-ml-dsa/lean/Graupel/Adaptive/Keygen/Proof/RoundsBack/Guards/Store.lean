import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Calls
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Store
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Deal
/-! # Part (b) on real messages, the points and the commitment of h: a party stores -/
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
open Wire.Guard (Tagging after_vows inside_stream turned_snd takes_low cut_zero store_eq)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {i j : Party} {n : ℕ} {x : Ground Λ U} {z : Tables Λ U} {V : Vault Λ} {C : Finset Party}

/-! ## Stored keys and coin keys -/
/-- The cells of stored keys, and the cells of points that parties other than h deal. -/
def Idle (h : Party) : Secret Λ → Prop | .inl (_, _, _, .stored _) => True | .inl (_, i, _, .point ..) => i ≠ h | _ => False
theorem spare_free {c : Secret Λ} (m : Idle h c) : ¬ Apart h k c := by
  rcases c with ⟨n, i, j, _ | _ | _ | _ | _⟩ | c <;> first | exact m.elim | exact fun ⟨_, _, c⟩ => m c.1 | exact fun ⟨_, _, c⟩ => c
theorem spare_turned {O n} {u : Keygen.Links.Input Λ.Name Λ.Hist} (m : ∀ n, Idle h (.inl (n, u))) : Idle h (.inl (turned O (n, u))) := by
  unfold turned; split_ifs <;> exact m _
theorem stored_on (keep : Retains U) (zero : S.keys = 0) (s) (q : z.2 = x.1) (a : ∀ c, Idle h c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (Still P (Idle h) V x z) (lawWith (storeL h U P o e S C) (prim (.stored i j s)) (V.store, x))
      (lawWith (storeR h U P e S C) (prim (.stored i j s)) (V, z)) := by
  let p : Lower Λ T N F Key := if j ∈ C then (·.2.2) <$> note (.fill (V.cell i j s) (e.named (min i j, max i j))) else pure 0
  have l : (laying h P o e C (.inr (.stored i j s)) V.store : Pieces Λ T N F _) = (·, V.store) <$> p.via down := by
    simp only [laying, keeping, p]; split_ifs <;> rfl
  have r : guarded N h (relay T N F P) C e S (.inr (.stored i j s)) V = (·, V) <$> p := by
    simp only [guarded, p, zero]; split_ifs <;> rfl
  refine call_on (c := .inr (.stored i j s)) ?_
  rw [l, r]
  refine map_on ((within_same keep ?_ q a).imp fun _ _ _ _ u => ⟨u.1, rfl, rfl, u.2⟩)
  simp only [p]; split_ifs
  exacts [⟨spare_turned fun _ => trivial, fun _ => trivial⟩, trivial]
theorem coin_on (zero : S.keys = 0) {s u} {A} (q : z.2 = x.1) : Exact (Still P A V x z)
    (lawWith (storeL h U P o e S C) (prim (.coinKey i s u)) (V.store, x)) (lawWith (storeR h U P e S C) (prim (.coinKey i s u)) (V, z)) := by
  refine call_on (c := .inr (.coinKey i s u)) ?_
  rw [guarded, zero]
  exact Coupled.pure ⟨rfl, rfl, rfl, .refl q⟩

/-! ## The first store -/
theorem keys_eq (h h' : Party) (V V' : Vault Λ) (w : V'.store = V.store) (i j s) (S : Stand) :
    Prod.fst <$> (guarded N h' (relay T N F P) C e S (.inr (.stored i j s)) V' : Lower Λ T N F _) =
      Prod.fst <$> guarded N h (relay T N F P) C e S (.inr (.stored i j s)) V := by
  have c : V'.cell i j s = V.cell i j s := by rw [Vault.cell, w]; rfl
  rw [guarded, guarded, c]; split_ifs <;> rfl
theorem keys_bare : ((bare k).keys N 0 e (relay T N F P) : Lower Λ T N F _) = k.keys N h e (relay T N F P) :=
  congrArg (_ <$> each 128 ·) (funext fun _ => congrArg (among _) (funext fun _ => keys_eq h 0 k.vault (bare k).vault rfl ..))
theorem within_keys : Within (Idle h) (k.keys N h e (relay T N F P) : Lower Λ T N F _) :=
  .map (.each fun i => .among fun j _ => .map (by
    simp only [guarded]; split_ifs
    exacts [⟨spare_turned fun _ => trivial, fun _ => trivial⟩, trivial]))
/-- A loop under two hosts, with a relation on each pair of results. -/
theorem each_pair {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {H : Hosting R σ} {H' : Hosting R' τ} {Inv : σ → τ → Prop} {n : ℕ}
    {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} {Post : Fin n → α → α → Prop}
    (step : ∀ j s t, Inv s t → Exact (fun r r' => Post j r.1 r'.1 ∧ Inv r.2 r'.2) (lawWith H (f j) s) (lawWith H' (f' j) t)) {s t} (first : Inv s t) :
    Exact (fun r r' => (∀ j, Post j (r.1 j) (r'.1 j)) ∧ Inv r.2 r'.2) (lawWith H (each n f) s) (lawWith H' (each n f') t) := by
  induction n generalizing s t with
  | zero => exact .pure ⟨fun j => j.elim0, first⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine seq_exact (step 0 s t first) fun u v ⟨c, m⟩ => ?_
    exact seq_exact (ih (f := fun j => f j.succ) (f' := fun j => f' j.succ) (Post := fun j => Post j.succ) (fun j => step j.succ) m)
      fun u' v' ⟨c', m'⟩ => .pure ⟨Fin.cases c c', m'⟩
theorem point_eq (w : Vault Λ) (i j s) : Prod.fst <$> (w.real N (relay T N F P) C (.inr (.point i j true s)) : Lower Λ T N F _) =
    (·.2.1) <$> note (.read (.inr (.inl (turned (w.store.2 i) ((w.store.1.names i j, min i j, max i j), i, j, .point s.1 s))))) := by
  rw [Vault.real, Wire.Guard.running_prim, Ring.answer, if_pos rfl, Ring.stream, if_neg (notMem_empty _)]; rfl
theorem through_same {c : Point} {s s' : Party → Point} (m : ∀ j ∈ follows T N i, s j = s' j) :
    Keygen.Whole.through T N i c s = Keygen.Whole.through T N i c s' := funext fun _ => sum_congr rfl fun v l => by
  rcases v with _ | v
  exacts [rfl, congrArg (_ • ·) (m v (by simpa using l))]
theorem sum_more {a a' : Party → Party → Point} {g : Party → Point} (m : ∀ i, a i = (if i = h then g else a' i) ∧ (i = h → a' i = 0)) (j) :
    coefficientElement (∑ i, a i j : Point).1 = coefficientElement (∑ i, a' i j : Point).1 + coefficientElement (g j).1 := by
  have : ∑ i, a i j = ∑ i, a' i j + g j := by
    rw [← add_sum_erase _ _ (mem_univ h), ← add_sum_erase _ (a' · j) (mem_univ h), (m h).1, if_pos rfl, (m h).2 rfl, Pi.zero_apply, zero_add,
      add_comm]
    exact congrArg (· + _) (sum_congr rfl fun i l => by rw [(m i).1, if_neg (mem_erase.1 l).1])
  rw [this, Prod.fst_add, map_add]
theorem spread_on (keep : Retains U) (cells : Cells T N h e k x.2.2.1 x.2.2.2 z.1) (q : z.2 = x.1) (lt : h.val < T) (said : (k.said h 24).isSome)
    (dealt : k.dealt) (u : Party → RQ) :
    Exact (fun r r' => (r.1 = fun j => r'.1 j + if j ∈ honest N k.fallen then 0 else
        coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1) ∧ Quiet P (Idle h) x r.2 z r'.2)
      (lawWith (pieces h U e S) ((spread T N (relay T N F P) (bare k) (fun _ => True) u : Lower Λ T N F _).via down) x)
      (lawWith (sheets U) (spread T N (relay T N F P) k (· ≠ h) u) z) := by
  rw [spread, spread, via_map, among, among, via_each]
  refine map_on ((each_pair (Inv := fun s t => Quiet P (Idle h) x s z t) (Post := fun i a a' =>
    a = (if i = h then Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given else a') ∧ (i = h → a' = 0)) ?_ (.refl q)).imp fun r _ r' _ ⟨m, g⟩ => ⟨?_, g⟩)
  · intro i s t g
    have c := cells.gain g.gains fun _ => spare_free
    by_cases own : i = h
    · subst own
      rw [if_pos ⟨trivial, lt, said⟩, if_neg fun m => m.1 rfl]
      refine Exact.of_support fun r hr r' hr' => ?_
      rw [mem_lawWith_pure.1 hr']
      rw [via_map] at hr
      obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
      rw [among, via_each] at hw
      obtain ⟨a₁, a₂⟩ := Keygen.Links.each_post (h := pieces i U e S) (Le := fun s s' => s' = s) (fun _ => rfl) (fun a b => b.trans a)
        (Pre := fun _ s' => s' = s) (Post := fun j v _ => j ∈ follows T N i → v = k.vault.given j) (fun _ _ _ _ _ => id)
        (fun j s' l v hv => by
          subst l
          split_ifs at hv with m
          · obtain ⟨a, a', a''⟩ := c.given dealt j m
            rw [point_eq, via_map] at hv
            obtain ⟨v', hv', rfl⟩ := mem_lawWith_map.1 hv
            rw [dealCell, if_pos m] at a'
            erw [lawWith_call, pieces_read] at hv'
            unfold Keygen.Links.Plant.planted at hv'
            erw [a'] at hv'
            simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hv'
            subst hv'
            exact ⟨rfl, fun _ => a'', fun _ _ => id⟩
          · rw [mem_lawWith_pure.1 hv]; exact ⟨rfl, fun l => absurd l m, fun _ _ => id⟩) (fun _ => rfl) w hw
      refine ⟨⟨?_, fun _ => rfl⟩, a₁ ▸ g⟩
      exact (through_same a₂).trans (if_pos rfl).symm
    · simp only [ne_eq, own, not_false_eq_true, true_and, if_false]
      refine (within_same keep ?_ g.gains.below.1 fun w m => c.same w (spare_free m)).imp fun _ _ _ _ m => ⟨⟨m.1, False.elim⟩, g.trans m.2⟩
      split_ifs
      exacts [.map (.among fun j _ => ⟨spare_turned fun _ => own, fun _ => trivial⟩), trivial]
  · funext j
    by_cases l : j ∈ honest N k.fallen
    · exact (if_pos l).trans (Eq.symm ((congrArg₂ (· + ·) (if_pos l) (if_pos l)).trans (add_zero _)))
    · have := sum_more m j
      refine (if_neg l).trans ?_
      dsimp only
      rw [if_neg l, if_neg l]
      convert this

/-! ## What the passed tests give at round 31 -/
section
variable {X : Secret Λ → Prop} {r : Party → Digest} (c : Midway h P e k B i X n x V z) (heard : Heard N k i (.openings r) V x.2.1.1)
  (ι : (k.seats i).round = 31)
include c heard ι
theorem said_all (hj : j ∈ honest N k.fallen) : k.said j 31 = some ((k.seats i).hist, (k.seats i).view) := by
  by_cases m : j = i
  exacts [by rw [m, ← ι]; exact c.order.now i (by omega), ι ▸ (heard.echo (.inr (by omega)) j hj m).1]
omit c in
theorem opening_all (hj : j ∈ honest N k.fallen) : r j = (k.seats j).opening := by
  by_cases m : j = i
  exacts [m ▸ heard.own r rfl, (heard.echo (.inr (by omega)) j hj m).2.2.2 r rfl]
theorem vows_all (hj : j ∈ honest N k.fallen) : (k.seats j).vows = (k.seats i).vows := by
  have u := (c.order.sent _ _ _ _ (said_all c heard ι hj)).vows rfl
  have v := (c.order.sent _ _ _ _ (said_all c heard ι c.mem)).vows rfl
  exact Part.vows.inj (Sum.inr.inj (Option.some.inj (u.symm.trans v)))
/-- The handle and the committed values are those that the layer holds. -/
theorem last_sound (hh : h ∈ honest N k.fallen) (cut : ∀ j : Party, N ≤ j.val → r j = 0) :
    (∀ g ∈ k.handle, Λ.group (Λ.digest ((k.seats i).hist.1, .inr (.openings r) :: (k.seats i).hist.2), (k.seats i).view.table.toPublished) = g) ∧
    ∀ j, Peer N h j → (partialInv MoulinUnaided.shareBits (((k.seats i).vows j).2 - (V.opened j).2)).getD 0 = k.commits j := by
  have vows := vows_all c heard ι hh
  refine ⟨fun g m => ?_, fun j l => ?_⟩
  · obtain ⟨B', rfl⟩ := Option.isSome_iff_exists.1 (c.order.base.2 (by rw [m]; rfl))
    obtain ⟨d', w, r', a₁, a₂, a₃, a₄, a₅⟩ := c.prints.stored B' rfl
    cases (a₁ i (mem_honest.2 ⟨(mem_honest.1 c.mem).1, fun u => (mem_honest.1 c.mem).2 (c.order.within B' rfl u)⟩)).symm.trans
      (said_all c heard ι c.mem)
    obtain rfl : r = r' := funext fun j => by
      by_cases u : N ≤ j.val
      · rw [cut j u, a₃ j u]
      by_cases v : j = h
      · rw [v, a₄, opening_all heard ι hh]
      obtain ⟨w, b₁, b₂⟩ := a₅ j ⟨not_le.1 u, v⟩
      obtain ⟨b₃, b₄⟩ := heard.opened r rfl j (not_le.1 u)
      exact c.prints.apart _ j _ _ _ _ v b₃ b₁ (b₄.trans (vows ▸ b₂.symm))
    exact Option.some.inj (a₂.symm.trans m)
  · obtain ⟨b₃, b₄⟩ := heard.opened r rfl j l.1
    have said := said_all c heard ι hh
    rw [← vows]
    exact c.prints.bound (by rw [said]; rfl) j _ _ l ((c.order.sent _ _ _ _ said).name ▸ b₃) (vows ▸ b₄)
end

/-! ## The store -/
theorem spare_tag {n i j u s} : ¬ Idle (Λ := Λ) h (.inl (n, i, j, .tag u s)) := id
theorem storing : Speaks (· = 31) := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i ι B n x V z p sealed tags g v c heard takes pass _
  obtain ⟨r, hr⟩ := (takes_low takes).2.2.2.2 ι
  obtain rfl : v = (k.seats i).view := (ι ▸ takes).last.1
  have hh := Plays.lead_honest fit c.order.safe
  have w := c.order; have me := w.me i
  have pad : V.pad = k.vault.pad := by rw [c.vault]
  have heard' : Heard N k i (.openings r) V x.2.1.1 := hr ▸ heard
  let s₀ := Seat.after { k.seats i with points := g } (p.cut N) sealed (k.seats i).view
  let s : Seat Λ := { s₀ with round := 32 }
  have next : Next (k.seats i) s (p.cut N) (k.seats i).view :=
    ⟨rfl, by rw [ι], rfl, rfl, rfl, rfl, after_vows _ _ sealed (k.seats i).view, fun _ => rfl, fun _ => rfl⟩
  have sound : k.Sound N h i (.reply p sealed tags) s V := heard.sound (by rw [c.store]) fun _ => by
    have := last_sound c heard' ι hh (cut_zero hr)
    rw [← hr] at this
    exact this
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 pass), if_pos ι]
  refine Coupled.mono (k := 1) (ε := 0) (map_on ?_) (fun _ _ => id) le_rfl zero_le
  rw [store_eq (s := s₀) me, ← c.store]
  refine seq_exact (among_on (A := Idle h) c.below (fun w m => c.cells.same w (spare_free m)) fun j _ _ _ q a => stored_on keep rfl _ q a)
    fun _ _ still => ?_
  obtain ⟨keys, x₁, z₁, rfl, rfl, q₁⟩ := Still.split still
  refine seq_exact (coin_on (A := Idle h) rfl q₁.gains.below.1) fun _ _ still => ?_
  obtain ⟨coin, x₁', z₁', rfl, rfl, q₁'⟩ := Still.split still
  have c₁ := c.quiet (q₁.trans q₁') (fun _ => spare_free) fun _ _ _ _ _ m => (spare_tag m).elim
  refine seq_exact (tags_on keep s₀ _ c₁.below fun w m => c₁.cells.same w (tagging_free m)) fun _ _ still => ?_
  obtain ⟨t, x₂, z₂, rfl, rfl, q₂⟩ := Still.split still
  dsimp only
  generalize hp : (⟨i, T, N, s₀.view.table, s₀.group, coefficientElement fun m => s₀.view.opened (.ok m) + s₀.points.1 m,
    update keys i coin⟩ : Secrets) = p'
  have c₂ : Midway h P e k B i (fun w => Wire.Guard.Tested k i w ∨ Tagging V s₀.me (.stored s₀.group) s₀.hist w) n x₂ V z₂ :=
    Midway.quiet { c₁ with tags := c₁.tags.more fun _ => .inl } q₂ (fun _ => tagging_free) fun _ _ _ _ _ => .inr
  have G : x₂.2.1.1 = x.2.1.1 := q₂.left.trans (q₁'.left.trans q₁.left)
  have grow : ∀ w u, fixed P x.1 w = some u → fixed P x₂.1 w = some u := fun w u m =>
    q₂.gains.below.2.1 w u (q₁'.gains.below.2.1 w u (q₁.gains.below.2.1 w u m))
  let k' : Wire.Desk Λ := { sent k i s V with handle := some (k.handle.getD p'.handle) }
  have m : Moved (fixed P x₂.1) k k' i s (p.cut N) (k.seats i).view :=
    ⟨⟨rfl, rfl, rfl, by rw [← c.store]; rfl, by rw [← c.store]; rfl, rfl⟩, next, rfl, One.takes_mono grow takes⟩
  have core : Core h P e k' (some (B.getD k.fallen)) (n + 128) x₂ z₂ := by
    refine ⟨c₂.below, c₂.fell, c₂.hashes, c₂.size.trans (by exact_mod_cast Nat.le_add_right ..),
      m.order c₂.order c₂.prints c.mem heard ?_ (iff_of_true rfl rfl) (if_pos ι).symm, m.tags c₂.order c₂.tags fun n j j' u s' l => l.imp id fun l => ?_,
      ?_, c₂.cells.turned m.turned rfl (show V.given = _ by rw [c.vault]) fun _ _ => next.dealt.trans (if_neg (by omega))⟩
    · rw [m.said_old (.inr (show 24 ≠ 32 by decide))]; exact w.dealt
    · obtain ⟨l₀, b₁, rfl, rfl⟩ := l.name
      obtain rfl : j' = i := l₀.trans me
      exact ⟨by rw [b₁, c.store]; rfl, by rw [Made, show k'.said j' 32 = _ from m.said_new]; rfl⟩
    rcases B with _ | B
    swap
    · obtain ⟨g, hd⟩ := Option.isSome_iff_exists.1 (w.base.1 rfl)
      exact m.prints c₂.order c₂.prints (.inr (by omega)) pad rfl (by simp only [k', hd, Option.getD_some])
    have hd : k.handle = none := Option.not_isSome_iff_eq_none.1 (mt w.base.2 nofun)
    have old := Moved.prints (k' := sent k i s V) ⟨⟨rfl, rfl, rfl, m.turned.names, m.turned.out, rfl⟩, next, rfl, m.takes⟩ c₂.order c₂.prints
      (.inr (by omega)) pad rfl rfl
    refine ⟨old.apart, old.bound, old.unvowed, old.vowed, fun _ f => ?_⟩
    cases f
    refine ⟨(k.seats i).hist, (k.seats i).view, r, fun j hj => m.said_keeps c₂.order (said_all c heard' ι hj), ?_, cut_zero hr,
      (opening_all heard' ι hh).trans (m.turned.field (·.opening) rfl h).symm, fun j u => ⟨_, G ▸ (heard.opened r hr j u.1).1, ?_⟩⟩
    · show some (k.handle.getD p'.handle) = _
      rw [hd, ← hp, ← hr]; rfl
    · rw [m.vows (by omega), vows_all c heard' ι hh]; exact (heard.opened r hr j u.1).2
  refine Coupled.pure (show Ends h U P d b o e y _ k B i _ _ ((some { tags := t }, some p', s), V.store, x₂) ((some { tags := t }, some p', s), V, z₂) from ?_)
  rw [Ends, endL, endR, if_neg fun u => u.2 (sound_echoed sound), if_neg fun u => u.2 sound]
  dsimp only
  by_cases f : k.handle.isSome
  · obtain ⟨g, hd⟩ := Option.isSome_iff_exists.1 f
    obtain ⟨B', rfl⟩ := Option.isSome_iff_exists.1 (w.base.2 f)
    have same : sent k i s V = k' := by simp only [k', sent, hd, Option.getD_some]
    rw [if_pos (show (bare k).handle.isSome from f), if_pos f]
    exact .pure ⟨rfl, ⟨rfl, same ▸ core⟩, rfl⟩
  rw [if_neg (show ¬ (bare k).handle.isSome from f), if_neg f, keys_bare (h := h), via_bind]
  have same : ({ sent k i s V with handle := p'.handle } : Wire.Desk Λ) = k' := by
    simp only [k', Option.not_isSome_iff_eq_none.1 f, Option.getD_none]
  have said := Wire.Guard.Deal.said_back w (ι := 31) (by omega) (by rw [said_all c heard' ι hh]; rfl)
  refine map_on (seq_exact (within_same (P := P) keep within_keys c₂.below fun w m => c₂.cells.same w (spare_free m)) fun u u' ⟨a, q₃⟩ => ?_)
  rw [via_bind]
  refine seq_exact (spread_on keep (c₂.cells.gain q₃.gains fun _ => spare_free) q₃.gains.below.1 fit.2.2 said (w.dealt.2 said) (shares k i))
    fun v v' ⟨a', q₄⟩ => ?_
  rw [a, a']
  refine (within_same (P := P) (A := Idle h) keep (p := changing d b k i p' _ _) ⟨trivial, fun _ => trivial⟩ q₄.gains.below.1
    fun w m => q₄.gains.same (q₃.gains.same (c₂.cells.same w (spare_free m)))).imp fun _ _ _ _ q₅ => ⟨rfl, ⟨rfl, ?_⟩, rfl⟩
  exact same ▸ core.quiet ((q₃.trans q₄).trans q₅.2) (fun _ => spare_free) fun _ _ _ _ _ => spare_tag
end Graupel.Adaptive.Keygen.RoundsBack.Guard
