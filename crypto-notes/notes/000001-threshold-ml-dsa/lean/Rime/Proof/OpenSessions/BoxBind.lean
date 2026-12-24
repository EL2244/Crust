import Rime.Proof.Functions
import Rime.Proof.OpenSessions.BoxHost
import Rime.Proof.OpenSessions.BoxQuiet
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {g : Table ℓ W} {C' : PieceSet (setting ℓ W)} {y : ℕ → Ghost ℓ W} {s : State ℓ W} {L : Links ℓ W}
  {won free : Bool} {b : Tries.State ℓ} {G : Group (setting ℓ W)} {E : PieceSet (setting ℓ W) → Pair} {l : Parties ℓ × ℕ × ℕ}
  {off : Option (Off ℓ)} {o o' : Other ℓ W} {K K' : Kept ℓ W}
theorem atLive_live {β : Type} (pick : Key) (v : Fin ℓ.K → β) (w : Index ℓ → β) (m) : atLive pick v w (live ℓ.K pick m) = v m := by
  unfold atLive
  rcases e : (List.finRange ℓ.K).find? (live ℓ.K pick · = live ℓ.K pick m) with _ | j
  · exact absurd (List.find?_eq_none.1 e m (List.mem_finRange m)) (by simp)
  · have := List.find?_some e
    exact congrArg v (live_injective _ _ (by simpa using this))
theorem atLive_map {β γ : Type} (f : β → γ) (pick : Key) (v : Fin ℓ.K → β) (w : Index ℓ → β) :
    atLive pick (fun m => f (v m)) (fun j => f (w j)) = fun j => f (atLive pick v w j) := by
  funext j; unfold atLive; cases (List.finRange ℓ.K).find? (live ℓ.K pick · = j) <;> rfl
theorem _root_.Rime.Sess.Hidden.eq {i j : Parties ℓ} {S : Set ℓ W} (a : Hidden C' i S) (b : Hidden C' j S) : i = j := Option.some.inj (a.symm.trans b)
def renewedTok (G : Group (setting ℓ W)) (i : Parties ℓ) (k : Tok ℓ W) (c : Cont ℓ) (pair : Index ℓ → Key × Dig) (v : Fin ℓ.K → Pair) : Tok ℓ W :=
  let x := atLive c.pick v fun j => (nonceOf (W := W) (placeOf ℓ i k.S.1) (pair j)).getD 0
  { k with pair := pair, x := x, hv := fun j => encodeHigh (Common.image G.A (x j)) }
theorem renew_left (i k c) {β : Type} (f : Option (Tok ℓ W) → M ℓ W (Low ℓ W) β) : fixed g (((left ℓ W).renew G i k c >>= f) K) =
    (each _ fun _ : Index ℓ => pairLaw W (placeOf ℓ i k.S.1)).bind fun pair => (each ℓ.K fun _ => nonceLaw W (placeOf ℓ i k.S.1)).bind
      fun v => fixed g (f (some (renewedTok G i k c pair v)) K) := rfl
theorem same_pads (G : Group (setting ℓ W)) (i : Parties ℓ) (S : Set ℓ W) (c : Cont ℓ) (t) : lawWith (host g) (each (β := Wraps ℓ) ℓ.n fun j =>
    if j ∈ S.1.erase i then own (.pad G.gid j S (c.cms j)) else pure 0) t = .pure (pads g G i S c, t) := by
  have nd : NoDraw (each (β := Wraps ℓ) ℓ.n fun j => if j ∈ S.1.erase i then
      (own (.pad G.gid j S (c.cms j)) : Side (fun _ : Bytes => Out) ℓ W _) else pure 0) :=
    noDraw_each fun j => by split; exacts [noDraw_call _, noDraw_pure _]
  rw [Same.each (fun j => Same.ite (same_own g (.pad G.gid j S (c.cms j))) (Same.pure 0)), fixed_eval _ nd, PMF.pure_map, eval_each]
  congr 2; funext j; unfold pads; split <;> rfl
theorem Asked.key (h : Asked g C' y s L b G E l off o o') : b.key = some G.key := by rw [h.core.key, h.body.img]; rfl
theorem Asked.row (h : Asked g C' y s L b G E l off o o') {S} (hid : Hidden C' l.1 S) :
    b.rows[s.kept.rows.idxOf (l.1, S)]? = some (placeOf ℓ l.1 S.1, shareOf E l.1 S) := by
  have m := h.core.all l.1 S (by simp [h.share]) hid
  rw [h.core.rows, List.getElem?_map, List.getElem?_idxOf m]; simp [h.share]
theorem renew_right (h : Asked g C' y s L b G E l off o o') {k : Tok ℓ W} (c : Cont ℓ) (hid : Hidden C' l.1 k.S)
    (a : Ext C' s.kept K) (cap : b.bound.length < W.qS) {β : Type} (f : Option (Tok ℓ W) → M ℓ W (Up ℓ W) β) :
    lawWith (host g) ((caller.renew G l.1 k c >>= f) (K.at b.bound.length)) (b, won) =
    (each _ fun _ : Index ℓ => pairLaw W (placeOf ℓ l.1 k.S.1)).bind fun pair => (each ℓ.K fun _ => nonceLaw W (placeOf ℓ l.1 k.S.1)).bind
      fun v => lawWith (host g) (f (some ((renewedTok G l.1 k c pair v).with k.x b.bound.length)) (K.at (b.bound.length + 1)))
        ({ b with bound := b.bound ++ [entry g G E l.1 (renewedTok G l.1 k c pair v) c] }, won) := by
  have row := h.row hid; rw [← a.rows] at row
  have key := h.key; have hA : b.A = G.A := h.core.A.trans h.body.A.symm
  rw [run_bind, with_bind]
  show (lawWith _ (each _ _ >>= _) _).bind _ = _
  rw [with_bind, same_pads, PMF.pure_bind]
  show (PMF.bind _ _).bind _ = _
  rw [PMF.bind_bind]; congr 1; funext pair
  show (lawWith _ (above _ >>= _) _).bind _ = _
  rw [with_bind, with_above, PMF.bind_bind]
  show (fixed _ (boxAnswer ..)).bind _ = _
  unfold boxAnswer
  simp only [key, Kept.at, row, if_pos cap, fixed_bind, fixed_map, fixed_draw, PMF.bind_map, PMF.bind_bind, comp]
  congr 1; funext v
  rw [fixed_eval _ (noDraw_each fun _ => noDraw_steer _ _ _ _ _), PMF.pure_bind, fixed_ret, PMF.pure_bind, with_pure, PMF.pure_bind]
  congr 2
  · simp only [Option.elim, renewedTok, Tok.with, hA, ← atLive_map fun x => encodeHigh (Common.image G.A x)]
  · have e : (fun m => c.sealed m - (∑ x, pads g G l.1 k.S c x + k.sw) (live ℓ.K c.pick m) + (encodeHigh (Common.image G.A (v m))).wrap) =
        fun m => c.sealed m - (∑ j, pads g G l.1 k.S c j + Tok.pad (renewedTok G l.1 k c pair v)) (live ℓ.K c.pick m) := by
      funext m; simp only [Pi.add_apply, Tok.pad, renewedTok, atLive_live]; abel
    have e' := congrArg (fun w : Fin ℓ.K → Wrap ℓ.t =>
      Hop.eval (hash g) (each ℓ.K fun m => (steer call G.A G.key ℓ.hidden c.mu.bytes (dec ℓ.t (w m)) : P _))) e
    have e'' : v = fun m => (renewedTok G l.1 k c pair v).x (live ℓ.K c.pick m) := by
      funext m; simp only [renewedTok, atLive_live]
    rw [hA, ← key]
    exact congrArg₂ (fun x p => (({ b with A := G.A, bound := b.bound ++ [⟨_, _, _, _, x, p, false⟩] } : Tries.State ℓ), won)) e'' e'
theorem Asked.fresh (h : Asked g C' y s L b G E l off o o') {S : Set ℓ W} {c : Cont ℓ} {msg sd v} (hid : Hidden C' l.1 S)
    (a : Ext C' s.kept K) (a' : Ext C' (wrote K (.cm G.gid l.1 S) sd v) K') (lg : Logged g G K S c msg) (cm : c.cms l.1 = v.1)
    (ap : K'.Apart) {n} (hn : n < b.bound.length) : (y n).c.ct ≠ c.ct := fun e => by
  have z := (h.body.entries n _ (List.getElem?_eq_getElem hn)).mono a (fun _ m => m)
  have ap := a'.apart ap
  have w := ext_wrote (C' := C') K (st := .cm G.gid l.1 S) sd v fun _ _ _ e => by cases e; exact hid
  generalize y n = u at z e
  obtain ⟨i', S', c', msg', sd'⟩ := u
  have e₁ := ap.1 _ (w.log z.logged.1) _ (w.log lg.1) e
  simp only [Sum.inl.injEq, Point.ct.injEq, true_and] at e₁
  obtain ⟨-, rfl, -, e₂, -⟩ := e₁
  obtain rfl : i' = l.1 := z.hidden.eq hid
  have e₃ : c'.cms l.1 = c.cms l.1 := congrFun (eq_of_heq e₂) ⟨_, hid.mem.1⟩
  have e₄ := ap.1 _ (w.log z.cm) _ List.mem_cons_self (e₃.trans cm)
  simp only [Stem.pt, Sum.inl.injEq, Point.cm.injEq, true_and] at e₄
  exact (List.nodup_cons.1 ap.2).1 (e₄ ▸ z.shown)
theorem Asked.full (h : Asked g C' y s L b G E l off o o') (cap : W.qS ≤ b.bound.length) {ct} (r : (roomOf s G free).bind ct = true) :
    ∃ n < b.bound.length, (y n).c.ct = ct := by
  have sub : (range b.bound.length).image (fun n => (y n).c.ct) ⊆ sessionIds (G := setting ℓ W) s.log := fun x hx => by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    exact mem_contents (h.body.entries n _ (List.getElem?_eq_getElem (mem_range.1 hn))).bind
  have card : #((range b.bound.length).image fun n => (y n).c.ct) = b.bound.length :=
    (card_image_of_injOn fun n a m c => h.body.inj n (mem_range.1 a) m (mem_range.1 c)).trans (card_range _)
  have few := h.body.few
  rcases (room_bind ..).1 r with r | r
  · rw [← eq_of_subset_of_card_le sub (by omega)] at r; simpa using r
  · have := card_le_card sub; omega
theorem Asked.bound (h : Asked g C' y s L b G E l off o o') {k : Tok ℓ W} {c : Cont ℓ} {msg sd lost} (hid : Hidden C' l.1 k.S)
    (a : Ext C' s.kept K) (a' : Ext C' (wrote K (.cm G.gid l.1 k.S) sd (k.cm, Tok.pad k)) K') (lg : Logged g G K k.S c msg)
    (cm : c.cms l.1 = k.cm) (r : (roomOf s G free).bind c.ct = true) (ap : K'.Apart) (x) :
    Core g C' (update y b.bound.length ⟨l.1, k.S, c, msg, sd⟩) (after s l ⟨off, some (k, some c)⟩ [.bind k.S c.ct msg] lost K')
      (update L l ⟨off, some (k.with x b.bound.length, some c)⟩) { b with bound := b.bound ++ [entry g G E l.1 k c] } := by
  have w := (ext_wrote (C' := C') K (st := .cm G.gid l.1 k.S) sd (k.cm, Tok.pad k) fun _ _ _ e => by cases e; exact hid).trans a'
  have sh : (Stem.cm G.gid l.1 k.S, sd) ∈ K'.shown := a'.shown.subset List.mem_cons_self
  have fresh := fun n => h.fresh (n := n) hid a a' lg cm ap
  refine h.core.next h.group (a.trans w) ap.2 (fun S ct m e => ?_) (few_bind h.body.few r ..) (fun n e z => ?_) (fun n hn m hm e => ?_)
    (fun l' _ n sl => ?_) rfl (.inr ⟨k, c, x, _, rfl, rfl, hid, ?_, ?_, ?_, ?_, ?_, ?_, cm⟩)
  · obtain ⟨rfl, rfl, rfl⟩ : S = k.S ∧ ct = c.ct ∧ m = msg := by simpa using e
    exact ⟨c, rfl, lg.mono w⟩
  · rcases lt_trichotomy n b.bound.length with hn | rfl | hn
    · rw [List.getElem?_append_left hn] at z; rw [update_of_ne hn.ne]
      exact (h.body.entries n e z).mono (a.trans w) (List.subset_append_right _ _)
    · obtain rfl : entry g G E l.1 k c = e := by simpa using z
      rw [update_self]
      refine ⟨hid, rfl, List.mem_cons_self, lg.mono w, cm ▸ a'.log List.mem_cons_self, sh, fun j p hp => ?_, nofun⟩
      simp only [entry, picks, eval_each] at hp
      exact steer_head _ _ _ _ _ _ p hp
    · rw [List.getElem?_eq_none (by simp; omega)] at z; cases z
  · simp only [List.length_append, List.length_singleton] at hn hm
    rcases (Nat.le_of_lt_succ hn).lt_or_eq with hn | rfl <;> rcases (Nat.le_of_lt_succ hm).lt_or_eq with hm | rfl
    · rw [update_of_ne hn.ne, update_of_ne hm.ne] at e; exact h.body.inj n hn m hm e
    · rw [update_of_ne hn.ne, update_self] at e; exact absurd e (fresh n hn)
    · rw [update_of_ne hm.ne, update_self] at e; exact absurd e.symm (fresh m hm)
    · rfl
  · have lt := (h.body.links l').slot sl
    refine ⟨List.getElem?_append_left lt, update_of_ne lt.ne _ _, ?_⟩
    rintro ⟨_, _, e, -, z⟩; cases e; exact lt.ne' z
  · simp [h.share]
  all_goals rw [update_self]
  · exact (a'.keep ap.2 _ List.mem_cons_self).trans (wrote_self ..)
  · exact sh
theorem steps_reveal (h : Asked g C' y s L b G E l off o o') (u pick cms sealed ctx msg) :
    Steps g C' s L b won G E l off o o' free (.reveal u pick cms sealed ctx msg) := by
  rcases h.pairs with ⟨rfl, -⟩ | ⟨k, c, x, n, rfl, rfl, -⟩
  swap
  · exact h.stay
  rcases o' with _ | ⟨k, _ | c⟩
  · exact h.stay
  swap
  · exact h.stay
  refine runs_ite (fun _ => runs_ite (fun cm => (twin_mu g _ _).then ?_) fun _ => h.gone (Ext.refl _)) fun _ => h.stay
  rintro ⟨mu, K₁⟩ h₁; have a₁ := grown (grows_mu _ _) (Ext.refl (C' := C') _) h₁
  refine (twin_look g _).then ?_
  rintro ⟨ct, K₂⟩ h₂; have a₂ := grown (grows_look _) a₁ h₂
  let c : Cont ℓ := ⟨mu, pick, ct, cms, sealed⟩
  have lg : Logged g G K₂ k.S c (format ctx msg) :=
    ⟨ct_logged _ _ _ _ _ _ h₂, (grown (grows_look _) (Ext.refl (C' := C') _) h₂).log (mu_logged _ _ h₁)⟩
  refine runs_ite (fun r => (Twin.up (Same.pure _)).then ?_) fun _ => h.gone a₂
  rintro ⟨sig, K₃⟩ h₃
  obtain rfl : K₃ = K₂ := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h₃)
  rcases sig with _ | sig
  · exact h.gone a₂
  refine runs_ite (fun hid => ?_) fun hid => (Twin.pure _).then ?_
  · by_cases cap : b.bound.length < W.qS
    · rw [renew_left, renew_right h c hid a₂ cap]
      refine Le.bind fun pair _ => Le.bind fun v _ => ?_
      refine (twin_shows g C' G _ _ _ _ (renewedTok G l.1 k c pair v) k.x b.bound.length pick).then fun z hz => Le.pure ?_
      refine (Classical.em _).symm.imp id fun ap => ⟨rfl, rfl, by simp, _, h.bound (k := renewedTok G l.1 k c pair v) (sd := z.1.1) hid a₂ ?_ lg cm r ap _⟩
      exact leaves_fixed (shows_hidden G ⟨l.1, s.ks l.1, E⟩ (renewedTok G l.1 k c pair v) pick hid K₃) z hz
    · obtain ⟨n, hn, e⟩ := h.full (not_lt.1 cap) r
      rw [renew_left]
      refine Le.dead _ fun w hw => ?_
      obtain ⟨pair, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
      obtain ⟨v, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
      refine leaves_fixed (P := fun a : Res (.reveal u pick cms sealed ctx msg) => ¬ a.2.Apart) ?_ w hw
      refine leaves_bind (shows_hidden G ⟨l.1, s.ks l.1, E⟩ (renewedTok G l.1 k c pair v) pick hid K₃) fun z hz => ?_
      exact fun ap => h.fresh hid a₂ hz lg cm ap hn e
  · rintro ⟨_, _⟩ hr; obtain ⟨⟩ := (PMF.mem_support_pure_iff _ _).1 hr
    refine (twin_shows g C' G _ _ _ _ k k.x k.slot pick).then fun z hz => Le.pure ?_
    have a₃ := grown (grows_shows G _ _ _) (Ext.refl (C' := C') _) hz
    refine (Classical.em _).symm.imp id fun ap => ⟨rfl, rfl, rfl, y, h.core.quiet h.group (a₂.trans a₃) ap.2 (fun S ct m e => ?_)
      (few_bind h.body.few r ..) rfl (.inr ⟨rfl, fun _ _ e => by cases e; exact hid⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ : S = k.S ∧ ct = c.ct ∧ m = format ctx msg := by simpa using e
    exact ⟨c, rfl, lg.mono a₃⟩
end Rime.Sess.Box
