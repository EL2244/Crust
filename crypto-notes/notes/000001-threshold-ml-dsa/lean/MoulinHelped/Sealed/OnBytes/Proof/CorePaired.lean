import MoulinHelped.Sealed.OnBytes.Proof.CoreInner
/-! # Two parties on one transcript end with one ready batch, and take the same steps in four rounds -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

section Paired
variable {O Q : Type} {R : Q → Type}
/-- The programs take the same steps on the same common parts, and end alike unless one fails. -/
def Paired : PartySteps G O Q R β → PartySteps G O Q R β → Prop
  | .send s k, p => p matches .fail ∨ ∃ s' k', p = .send s' k' ∧ s'.step = s.step ∧ s'.spread = s.spread ∧
      ∀ r l l', (s.spread = false → l' = l) → Paired (k r l) (k' r l')
  | .ask x k, p => p matches .fail ∨ ∃ k', p = .ask x k' ∧ ∀ y, Paired (k y) (k' y)
  | .done a, p => p matches .fail ∨ p = .done a
  | .fail, _ => True
theorem paired_fail (p : PartySteps G O Q R β) : Paired p .fail := by cases p <;> first | trivial | exact .inl rfl
theorem Paired.bind {p p' : PartySteps G O Q R α} {f f' : α → PartySteps G O Q R β} (h : Paired p p') (h' : ∀ a, Paired (f a) (f' a)) :
    Paired (p >>= f) (p' >>= f') := by
  show Paired (p.bind f) (p'.bind f')
  induction p generalizing p' with
  | fail => trivial
  | done a => obtain u | rfl := h
              · cases p' <;> first | exact paired_fail _ | cases u
              · exact h' a
  | send s k ih =>
    obtain u | ⟨s', k', rfl, a, b, c⟩ := h
    · cases p' <;> first | exact paired_fail _ | cases u
    · exact .inr ⟨s', _, rfl, a, b, fun r l l' e => ih r l (c r l l' e)⟩
  | ask x k ih =>
    obtain u | ⟨k', rfl, c⟩ := h
    · cases p' <;> first | exact paired_fail _ | cases u
    · exact .inr ⟨_, rfl, fun y => ih y (c y)⟩
theorem paired_done (a : α) : Paired (pure a : PartySteps G O Q R α) (pure a) := .inr rfl
theorem paired_exchange {m m' : Outgoing G O} (a : m'.step = m.step := by rfl) (b : m'.spread = false := by rfl) (c : m.spread = false := by rfl) :
    Paired (exchange m : PartySteps G O Q R _) (exchange m') := .inr ⟨_, _, rfl, a, b.trans c.symm, fun _ _ _ e => by rw [e c]; exact .inr rfl⟩
theorem paired_fitted (s f x) : Paired (fitted s f x : PartySteps G O Q R _) (fitted s f x) := by
  unfold fitted; cases fit G.point s f x
  exacts [trivial, .inr rfl]
theorem paired_require (p q : Prop) : Paired (require p : PartySteps G O Q R _) (require q) := by
  unfold require; split_ifs
  exacts [.inr rfl, .inl rfl, trivial, trivial]
theorem paired_listing {i j s s' e e' step} {x x' : O → Vals} : Paired (listing i s e x step : PartySteps G O Q R _) (listing j s' e' x' step) :=
  Paired.bind paired_exchange fun _ => paired_done _
theorem Paired.send {s s' : Outgoing G O} {k k' : Broadcast G → (Party G → Vals) → PartySteps G O Q R β} (h : Paired (.send s k) (.send s' k')) :
    s'.step = s.step ∧ ∀ r (x x' : Party G → Vals), Paired (k r (if s.spread then x else r.list)) (k' r (if s'.spread then x' else r.list)) := by
  obtain u | ⟨_, _, e, a, b, c⟩ := h
  · cases u
  cases e
  exact ⟨a, fun r x x' => c r _ _ fun u => by rw [b, u]; rfl⟩
end Paired
theorem Paired.asked {o : Oracles} {p p' : PostCommit G β} (h : Paired p p') : Paired (Hop.eval o (Sessions.asked p)) (Hop.eval o (Sessions.asked p')) := by
  induction p generalizing p' with
  | fail => trivial
  | ask x k ih =>
    obtain u | ⟨k', rfl, c⟩ := h
    · cases p' <;> first | exact paired_fail _ | cases u
    · rw [eval_asked, eval_asked]; exact ih _ (c _)
  | done a => obtain u | rfl := h
              · cases p' <;> first | exact paired_fail _ | cases u
              · exact .inr rfl
  | send s k ih =>
    have h' := h
    obtain u | ⟨s', k', rfl, -⟩ := h
    · cases p' <;> first | exact paired_fail _ | cases u
    · exact h'
variable {t : Task G} {i j : Party G}
theorem paired_coin {x x'} : Paired (openCoin t i x) (openCoin t j x') := paired_listing.bind fun _ => (paired_fitted _ _ _).bind fun _ => paired_done _
theorem paired_shows (Pl : Plan) (p : Program Affine β) : ∀ c seen m x x', Paired (Pl.openings t i p c seen m x) (Pl.openings t j p c seen m x') := by
  induction p with
  | done b => exact fun _ _ _ _ _ => .inr rfl
  | fail => exact fun _ _ _ _ _ => trivial
  | step c k ih => exact fun _ _ _ _ _ => .inr ⟨_, _, rfl, rfl, rfl, fun _ _ _ _ => ih _ _ _ _ _ _⟩
theorem paired_check (Pl : Plan) (l m) : Paired (Pl.check t i l m) (Pl.check t j l m) :=
  have fold (a b) {x x'} : Paired (foldRound t i a b x) (foldRound t j a b x') := Paired.bind paired_exchange fun _ => paired_done _
  paired_coin.bind fun _ => (fold _ _).bind fun _ => paired_coin.bind fun _ => (fold _ _).bind fun _ => paired_coin.bind fun _ => (paired_require _ _).bind fun _ =>
    paired_listing.bind fun _ => (paired_fitted _ _ _).bind fun _ => (paired_require _ _).bind fun _ => (paired_fitted _ _ _).bind fun _ => paired_done _
theorem paired_packed {r : Broadcast G} (p : Program Affine β) : ∀ n seen u, Paired (Packed.openings t i r p n seen u) (Packed.openings t j r p n seen u) := by
  induction p with
  | done b => exact fun _ _ _ => trivial
  | fail => exact fun _ _ _ => trivial
  | step c k ih =>
    intro n seen u
    unfold Packed.openings
    split
    · exact .inr ⟨_, _, rfl, rfl, rfl, fun _ _ _ _ => ih _ _ _ _⟩
    · refine .inr ⟨_, _, rfl, rfl, rfl, fun _ _ _ _ => ?_⟩
      dsimp only
      split
      exacts [.inr rfl, trivial]
theorem paired_packedCheck (l l') : Paired (Packed.check t i l l') (Packed.check t j l l') :=
  have fold (a b c) {x y z x' y' z'} : Paired (Packed.foldRound t i a b c x y z) (Packed.foldRound t j a b c x' y' z') := Paired.bind paired_exchange fun _ => paired_done _
  paired_listing.bind fun _ => (paired_fitted _ _ _).bind fun _ => (paired_require _ _).bind fun _ => (fold _ _ _).bind fun _ => paired_coin.bind fun _ =>
    (fold _ _ _).bind fun _ => paired_coin.bind fun _ => (paired_require _ _).bind fun _ =>
    paired_listing.bind fun _ => (paired_fitted _ _ _).bind fun _ => (paired_fitted _ _ _).bind fun _ => paired_require _ _
theorem paired_party (b : Batched t) : Paired (t.plan.party t i) (t.plan.party t j) := by
  obtain ⟨S, key, K, rfl⟩ := b
  refine Paired.bind paired_exchange fun _ => ?_
  split
  · exact Paired.bind paired_exchange fun _ => Paired.bind paired_exchange fun _ => (paired_require _ _).bind fun _ =>
      (paired_packed _ _ _ _).bind fun _ => (paired_packedCheck _ _).bind fun _ => Paired.bind paired_exchange fun _ =>
      (paired_require _ _).bind fun _ => paired_done _
  · refine Paired.bind paired_exchange fun _ => ?_
    rw [if_pos (show (Task.batch S key K).receivers = ∅ from rfl), if_pos (show (Task.batch S key K).receivers = ∅ from rfl)]
    exact Paired.bind paired_exchange fun _ => (paired_require _ _).bind fun _ => (paired_shows _ _ _ _ _ _ _).bind fun _ =>
      (paired_check _ _ _).bind fun _ => Paired.bind paired_exchange fun _ => paired_done _
theorem paired_loading (key word told) : Paired (some <$> openMaskedKey t i key word told) (some <$> openMaskedKey t j key word told) := by
  refine .inr ⟨_, _, rfl, rfl, rfl, fun r l l' _ => ?_⟩
  show Paired (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted t.parties t.f l) _) _) _) (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted t.parties t.f l') _) _) _)
  unfold fitted
  rcases fit G.point t.parties t.f l with _ | own
  · trivial
  rcases fit G.point t.parties t.f l' with _ | own'
  · exact paired_fail _
  refine Paired.bind (Paired.bind ?_ fun _ => ?_) fun _ => paired_done _
  · exact paired_listing.bind fun _ => (paired_fitted _ _ _).bind fun _ => paired_done _
  · exact .inr ⟨_, rfl, fun _ => .inr rfl⟩
theorem paired_fast (p ts m) : Paired ((fun _ => none) <$> fastSigning t i p ts m : PostCommit G (Option ReadyBatch)) ((fun _ => none) <$> fastSigning t j p ts m) := by
  have sm {l n x x' step own own' holds holds'} : Paired (summed (G := G) l n x step own holds) (summed l n x' step own' holds') := Paired.bind paired_exchange fun _ => paired_done _
  have ak (x : Ask) : Paired (ask x : PostCommit G _) (ask x) := .inr ⟨_, rfl, fun _ => .inr rfl⟩
  exact Paired.bind ((ak _).bind fun _ => sm.bind fun _ => (ak _).bind fun _ => (paired_require _ _).bind fun _ => sm.bind fun _ => sm.bind fun _ => sm.bind fun _ => trivial)
    fun _ => paired_done _

variable {g : Fix G} {K : Keys G} {recs : Shares G} {x x' : Sown G}
/-- The present runs of two parties are paired, and their pools are equal. -/
def Abreast (m m' : Memory G) : Prop :=
  (m.phases 0 = none → m'.phases 0 = none → ∀ a ∈ m.batch, ∀ a' ∈ m'.batch, ∀ k ∈ a.wait, ∀ k' ∈ a'.wait, ∀ s ∈ a.log.head?, ∀ s' ∈ a'.log.head?,
    Paired (.send s.1 k) (.send s'.1 k')) ∧
  ∀ c ∈ m.phases 0, ∀ c' ∈ m'.phases 0, (∀ k ∈ c.wait, ∀ k' ∈ c'.wait, ∀ s ∈ c.log.head?, ∀ s' ∈ c'.log.head?, Paired (.send s.1 k) (.send s'.1 k')) ∧
    ∀ p ∈ c.result.join, ∀ p' ∈ c'.result.join, p' = p
theorem Abreast.dead {y : Out G × Memory G} (d : InDead y) (m : Memory G) : Abreast y.2 m ∧ Abreast m y.2 :=
  ⟨⟨fun u _ a v _ _ k w => (by rw [d.2.2 u a v] at w; cases w), fun c v _ _ => ⟨fun k w => (by rw [(d.2.1 c v).1] at w; cases w), fun p w => by rw [(d.2.1 c v).2] at w; cases w⟩⟩,
   ⟨fun _ u _ _ a v _ _ k w => (by rw [d.2.2 u a v] at w; cases w), fun _ _ c v => ⟨fun _ _ k w => (by rw [(d.2.1 c v).1] at w; cases w),
      fun _ _ p w => by rw [(d.2.1 c v).2] at w; cases w⟩⟩⟩
theorem abreast_next {c c' : Phase G} {p p'} (h : Paired p p') (w : c.wait = none) (w' : c'.wait = none) (r : c.result = none) (r' : c'.result = none) {τ τ'} :
    let b := (sendP τ c p).2; let b' := (sendP τ' c' p').2
    (∀ k ∈ b.wait, ∀ k' ∈ b'.wait, ∀ s ∈ b.log.head?, ∀ s' ∈ b'.log.head?, Paired (.send s.1 k) (.send s'.1 k')) ∧
    ∀ q ∈ b.result.join, ∀ q' ∈ b'.result.join, q' = q := by
  refine ⟨fun k u k' u' s v s' v' => ?_, fun q v q' v' => ?_⟩
  · cases p <;> simp only [sendP, Sessions.next, w] at u v <;> cases u
    cases p' <;> simp only [sendP, Sessions.next, w'] at u' v' <;> cases u'
    cases v; cases v'; exact h
  · cases p <;> simp only [sendP, Sessions.next, r] at v <;> first | (cases v; done) | skip
    obtain u | rfl := h
    · cases p' <;> cases u
      simp only [sendP, Sessions.next, r'] at v'; cases v'
    · exact Option.some.inj (v'.symm.trans v)
theorem abreast_at (ad : Admits x.i (mine recs x.i) t) (ad' : Admits x'.i (mine recs x'.i) t) (H : Hist G) : ∀ H' : Hist G, H.map (·.1) = H'.map (·.1) →
    Abreast (batchAt D g K recs t x H).2 (batchAt D g K recs t x' H').2 := by
  obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
  obtain ⟨-, -, mem', sh'⟩ := admits_iff.1 ad'
  induction H with
  | nil =>
    intro H' e
    obtain rfl : H' = [] := List.map_eq_nil_iff.1 e.symm
    have e : batchAt D g K recs t x [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem, sh⟩)
    have e' : batchAt D g K recs t x' [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem', sh'⟩)
    have pr : Paired (second t x.i) (second t x'.i) := (Paired.send (paired_party (i := x.i) (j := x'.i) ⟨S, key, n, bt⟩)).2 {} 0 0
    rw [e, e']
    refine ⟨fun _ _ a u a' u' k w k' w' s v s' v' => ?_, nofun⟩
    cases u; cases u'
    generalize second t x.i = p at pr w v; generalize second t x'.i = p' at pr w' v'
    cases p <;> cases w; cases p' <;> cases w'; cases v; cases v'; exact pr
  | cons e H ih =>
    rintro (_ | ⟨⟨r', h'⟩, H'⟩) eq
    · cases eq
    obtain ⟨r, h⟩ := e
    obtain ⟨rfl, eq'⟩ : r = r' ∧ H.map Prod.fst = H'.map Prod.fst := List.cons.inj eq
    clear eq; have eq := eq'
    have len : H'.length = H.length := by simpa using (congrArg List.length eq).symm
    by_cases q : r.request.1 ≠ []
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_pos q]; exact ⟨fun _ _ => nofun, nofun⟩
    have st := (stage_at (D := D) (g := g) (K := K) ad H).2
    have st' := (stage_at (D := D) (g := g) (K := K) ad' H').2
    have ih := ih H' eq
    have rest {x : Sown G} {H h} (u : InReady t H (batchAt D g K recs t x H) ∨ InDead (batchAt D g K recs t x H)) :
        batchAt D g K recs t x ((r, h) :: H) = ((.quiet, 0), (batchAt D g K recs t x H).2) := by
      rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q, calm, rests u]
    have short {x : Sown G} {H} (ad : Admits x.i (mine recs x.i) t) (u : InEarly g K t x H (batchAt D g K recs t x H) ∨ InLoad t x H (batchAt D g K recs t x H)) :
        H.length < lockAt t + 2 := Sent.short (D := D) (g := g) (K := K) ad (by
      obtain ⟨-, -, _, _, _, -, -, -, -, u, -⟩ | ⟨-, -, -, _, _, _, -, -, -, -, -, u, -⟩ := u <;> exact ⟨_, u⟩)
    rcases st' with st' | st' | st' | st'
    rotate_right
    · rw [rest (.inr st')]; exact (Abreast.dead st' _).2
    all_goals rcases st with st | st | st | st
    any_goals (rw [rest (.inr st)]; exact (Abreast.dead st _).1)
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q, show batchAt D g K recs t x' ((r, h') :: H') = _ from if_neg q]
      generalize batchAt D g K recs t x H = y at ih st; generalize batchAt D g K recs t x' H' = y' at ih st'
      obtain ⟨-, p₀, a, s, k, ba, tr, w, hd, -, -, -⟩ := st
      obtain ⟨-, p₀', a', s', k', ba', tr', w', hd', -, -, -⟩ := st'
      have pr := (Paired.send (ih.1 p₀ p₀' a ba a' ba' k w k' w' _ hd _ hd')).2 r (h false) (h' false)
      simp only [calm, eval_reply, ba, ba', if_neg q, p₀, p₀', if_true, eval_before]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · exact ⟨fun _ _ _ v _ _ _ w => (by cases v; cases w), fun c v => by cases p₀.symm.trans v⟩
      rcases took_cases w' hd' r h' (fun _ _ => true) with ⟨z, u', -⟩ | u' <;> rw [u']
      · exact ⟨fun _ _ _ _ _ v _ _ _ w => (by cases v; cases w), fun _ _ c v => by cases p₀'.symm.trans v⟩
      dsimp only at pr ⊢
      generalize k r _ = p at pr; generalize k' r _ = p' at pr
      let b := tookEarly x.i (coinsAt g t x H r) a r h; let b' := tookEarly x'.i (coinsAt g t x' H' r) a' r h'
      have tb : b'.transcript = b.transcript := by simp only [b, b', tookEarly, tr, tr', eq]
      cases p with
      | ask z => exact z.elim
      | fail => exact ⟨fun _ _ _ v _ _ _ w => (by cases v; cases w), fun c v => by cases p₀.symm.trans v⟩
      | send s₁ k₁ =>
        refine ⟨fun _ n' _ v _ v' _ w₁ _ w₁' _ z _ z' => ?_, fun c v => by cases p₀.symm.trans v⟩
        obtain u₁ | ⟨_, _, rfl, -⟩ := id pr
        · cases p' <;> cases u₁
          cases v'; cases w₁'
        · cases v; cases v'; cases w₁; cases w₁'; cases z; cases z'; exact pr
      | done z =>
        obtain u₁ | rfl := pr
        · cases p' <;> cases u₁
          exact ⟨fun _ _ _ _ _ v _ _ _ w => (by cases v; cases w), fun _ _ c v => by cases p₀'.symm.trans v⟩
        obtain ⟨S', n', af⟩ : ∃ S' n', t.afterCommit = .batch S' key n' := by subst bt; rcases n with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
        have af₁ : b.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t, ← af]; simp only [b, tookEarly, tr]
        simp only [onEarly]
        rw [commit_batch af₁, commit_batch (a := b') (tb ▸ af₁), loading, loading, tb]
        refine ⟨fun u => (by simp at u), fun c v c' v' => ?_⟩
        cases v; cases v'
        exact abreast_next (paired_loading _ _ _).asked rfl rfl rfl rfl
    · have := st.1; have := st'.1; omega
    · have := st.1; have := st'.1; omega
    · have := st.1; have := st'.1; omega
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q, show batchAt D g K recs t x' ((r, h') :: H') = _ from if_neg q]
      generalize batchAt D g K recs t x H = y at ih st; generalize batchAt D g K recs t x' H' = y' at ih st'
      obtain ⟨-, -, bs, c, s, k, p₀, -, res, w, hd, -⟩ := st
      obtain ⟨-, -, bs', c', s', k', p₀', -, res', w', hd', -⟩ := st'
      obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
      obtain ⟨a', ba'⟩ := Option.isSome_iff_exists.1 bs'
      have pr := ((Paired.send ((ih.2 c p₀ c' p₀').1 k w k' w' _ hd _ hd')).2 r (h false) (h' false)).asked (o := ora g)
      simp only [calm, eval_reply, ba, ba', if_neg q, p₀, p₀', eval_after]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · refine ⟨fun u => (by simp at u), fun _ v _ _ => ?_⟩
        cases v; exact ⟨nofun, fun p v => by rw [show (tookLate c r).result = none from res] at v; cases v⟩
      rcases took_cases w' hd' r h' (fun _ _ => true) with ⟨z, u', -⟩ | u' <;> rw [u']
      · refine ⟨fun u => (by simp at u), fun _ _ _ v => ?_⟩
        cases v; exact ⟨fun _ _ => nofun, fun _ _ p v => by rw [show (tookLate c' r).result = none from res'] at v; cases v⟩
      refine ⟨fun u => (by simp at u), fun _ v _ v' => ?_⟩
      cases v; cases v'
      exact abreast_next (c := tookLate c r) (c' := tookLate c' r) pr rfl rfl res res'
    · have := st.1; have := short ad' (.inr st'); omega
    · have := st'.1; have := short ad (.inl st); omega
    · have := st'.1; have := short ad (.inr st); omega
    · rw [rest (.inl st), rest (.inl st')]; exact ih
/-- Four-round phases on one task and one pool take the same steps. -/
theorem quick_abreast {o : Oracles} {a a' : Phase G} {ts m} (e : a'.transcript.task = a.transcript.task) (e' : ∀ p ∈ a.result.join, ∀ p' ∈ a'.result.join, p' = p)
    (Y : List Vals) : ∀ b ∈ quickAt o a ts m Y, ∀ b' ∈ quickAt o a' ts m Y, ∃ f k f' k', b.log.head? = some (f, {}) ∧ b.wait = some k ∧
      b'.log.head? = some (f', {}) ∧ b'.wait = some k' ∧ Paired (.send f k) (.send f' k') := by
  induction Y with
  | nil =>
    intro b u b' u'
    obtain ⟨p, v, u⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨p', v', u'⟩ := Option.bind_eq_some_iff.1 u'
    cases e' p v p' v'
    have pr := (paired_fast (t := a.transcript.task) (i := a.party) (j := a'.party) p ts m).asked (o := o)
    rw [e] at u'
    split at u <;> cases u
    split at u' <;> cases u'
    rename_i f k z _ f' k' z'
    rw [z, z'] at pr
    exact ⟨f, k, f', k', rfl, rfl, rfl, rfl, pr⟩
  | cons y Y ih =>
    intro b u b' u'
    obtain ⟨c, v, u⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨c', v', u'⟩ := Option.bind_eq_some_iff.1 u'
    obtain ⟨f, k, f', k', -, w, -, w', pr⟩ := ih c v c' v'
    rw [w, Option.bind_some] at u; rw [w', Option.bind_some] at u'
    obtain z | ⟨_, _, z, -, -, pr⟩ := pr <;> cases z
    have pr := (pr { sum := y } 0 0 fun _ => rfl).asked (o := o)
    split at u <;> cases u
    split at u' <;> cases u'
    rename_i f₁ k₁ z _ f₁' k₁' z'
    rw [z, z'] at pr
    exact ⟨f₁, k₁, f₁', k₁', rfl, rfl, rfl, rfl, pr⟩
theorem quick_step {o : Oracles} {a a' b b' : Phase G} {ts m Y} (e : a'.transcript.task = a.transcript.task) (e' : ∀ p ∈ a.result.join, ∀ p' ∈ a'.result.join, p' = p)
    (h : quickAt o a ts m Y = some b) (h' : quickAt o a' ts m Y = some b') : stepOf b' = stepOf b := by
  obtain ⟨f, k, f', k', u, -, u', -, pr⟩ := quick_abreast e e' Y b h b' h'
  simp only [stepOf, u, u', Option.elim, pr.send.1]
end MoulinHelped.Sealed.OnBytes.Core
