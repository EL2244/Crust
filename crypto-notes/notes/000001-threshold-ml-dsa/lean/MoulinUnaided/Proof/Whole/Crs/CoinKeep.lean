import MoulinUnaided.Proof.Whole.Crs.ChainKeep
import MoulinUnaided.Proof.Whole.Crs.CoinPair
open Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge entry piece Bound)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store)
open MoulinUnaided.Whole.KeyStore.Chain (look_cons look_filter)
open MoulinUnaided.Whole.CrsLayer.Chain (Head Level Began Old Leader nonce opened kept_opened piece_opening)
variable {G : Setup} {F : Face G} {D : Finset (Fin 256)} (name : Digest G → Piece) (ρ : Rules G) (k : Supply D G)

def slotOf (t : Moulin.Engine.Task G) : Slot G := t.moment.elim (.inl false) fun n => (Source.string 0 n).slot
def fourOf (t : Moulin.Engine.Task G) : Slot G := .inl (t.kind matches .hand ..)
def forced (i : Slot G) (e : Echo) (d : Digest G) : Piece :=
  ∑ j ∈ e.pieces d.1 ∩ G.C, piece (LatticeCommit.read ((k.1.ring i).2 j) (entry e (d.2.getLast?.elim [] (·.aux j)))).list
def Led (u : Book G (Slot G)) (w : World G) (S : Coins G) (h : Party G) (e : Echo) (d : Digest G) (l : List ℕ) : Prop :=
  ∃ (f : Party G → Piece) (v : Val G), S (name d.near, e, piece l + ∑ i ∈ (d.1.old \ G.C).erase h, f i + forced k (slotOf d.1) e d) = some v ∧
    w.coin e d = v.1 ∧ ∀ i ∈ (d.1.old \ G.C).erase h, ∀ c, nonce d i = some c → Head w c i d.1 →
      ∃ x, u.drawn.lookup c = some x ∧ (x (number e)).1 = f i
def spotFour (u : Book G (Slot G)) (d : Digest G) : Point G :=
  (name d, .four, ∑ i ∈ d.1.new \ G.C, (u.notes.opened.lookup (i, .four, d)).getD 0 + forced k (fourOf d.1) .four d)
structure Fit (u : Book G (Slot G)) (w : World G) (n : ℕ) (S T : Coins G) : Prop where
  tidy : w.Tidy ρ
  rings : ∀ c j t, Head w c j t → ∃ r x, u.rings.lookup c = some r ∧ u.drawn.lookup c = some x ∧ Good G r.source ∧
    r.source.slot = slotOf t ∧ r.two = (k.1.ring (slotOf t)).1 ∧ r.four = (k.1.ring (fourOf t)).1
  kept : ∀ c e y, u.notes.kept.lookup (c, e) = some y → (e = 1 → c ∉ u.moments) ∧ ∃ x, u.drawn.lookup c = some x ∧ (x e).1 = y.1
  held : ∀ c j t e, Head w c j t → e.Tossed → u.notes.kept.lookup (c, number e) = none →
    ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ nonce τ.dg j = some c
  sent : ∀ i e d l, u.notes.sent.lookup (i, e, d) = some l → Old w d ∧ (∃ τ ∈ w.tags, τ.party = i ∧ τ.echo = e ∧ τ.dg.under e = d) ∧
    e ≠ .final ∧ (e ≠ .four → ∃ c, nonce d i = some c ∧ Head w c i d.1 ∧ if (honest d.1.old).head? = some i then
      Led name k u w S i e d l ∧ (e = .two → d.1.to.isSome → c ∈ u.moments) else ∃ x, u.drawn.lookup c = some x ∧ (x (number e)).1 = piece l)
  once : u.moments.Nodup ∧ ∀ c ∈ u.moments, Leader w c
  leaders : u.leads ≤ G.R ∧ ∃ L : Finset ℕ, #L ≤ u.leads ∧ ∀ c, Leader w c → c ∈ L
  totals : ∀ c s, u.totals.lookup c = some s → c < w.runs.length ∧ (Leader w c → c ∈ u.moments)
  gates : ∀ home s m, some (home, s, m) ∈ u.gates → m < G.R
  count : n + u.notes.kept.countP (·.1.2 ≠ 3) ≤ 3 * u.notes.made.length ∧ u.notes.made.length ≤ ρ.nb
  sets : ∃ P : List (Point G), P.length ≤ n ∧ ∀ p v, S p = some v → p ∈ P ∧ p.2.1 ≠ .four
  fours : ∀ d g, w.fours.lookup d = some g → (∀ i ∈ d.1.new \ G.C, (u.notes.opened.lookup (i, .four, d)).isSome) ∧
    ∃ v, T (spotFour name k u d) = some v ∧ v.2 = g
variable {name ρ k} {u u' : Book G (Slot G)} {w w' : World G} {n : ℕ} {S T T' : Coins G} {c : ℕ} {j : Party G} {t : Moulin.Engine.Task G}
  {d : Digest G} {e : Echo}

theorem fit_empty (h : ρ.Ok) : Fit name ρ k .empty .empty 0 (fun _ => none) fun _ => none :=
  ⟨tidy_empty h, fun _ _ _ h => (nomatch h.lt), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h.lt), fun _ _ _ _ h => (nomatch h),
    ⟨List.nodup_nil, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, ∅, le_rfl, fun _ ⟨_, _, h, _⟩ => nomatch h.lt⟩, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), ⟨le_rfl, Nat.zero_le _⟩,
    ⟨[], le_rfl, fun _ _ h => nomatch h⟩, fun _ _ h => nomatch h⟩
theorem Fit.table (h : Fit name ρ k u w n S T) (g : ∀ p v, T p = some v → T' p = some v) : Fit name ρ k u w n S T' :=
  ⟨h.tidy, h.rings, h.kept, h.held, h.sent, h.once, h.leaders, h.totals, h.gates, h.count, h.sets,
    fun d a e => let ⟨a, v, b, c⟩ := h.fours d a e; ⟨a, v, g _ _ b, c⟩⟩
theorem Fit.moments_le (h : Fit name ρ k u w n S T) : u.moments.length ≤ G.R := by
  obtain ⟨cap, L, hL, m⟩ := h.leaders
  rw [← List.toFinset_card_of_nodup h.once.1]
  exact ((card_le_card fun c hc => m c (h.once.2 c (List.mem_toFinset.1 hc))).trans hL).trans cap
theorem tossed (h1 : e ≠ .four) (h2 : e ≠ .final) : e.Tossed := by cases e <;> simp_all [Echo.Tossed]
theorem coin_keep {l} (hl : w'.tags = l ++ w.tags) (hj : (honest d.1.old).head? = some j)
    (hn : ∀ τ ∈ l, τ.party = j → τ.echo = e → τ.dg ≠ d) : w'.coin e d = w.coin e d := by
  have ho := (mem_sdiff.1 (mem_of_head_honest hj)).1
  simp only [World.coin, hj, Option.bind_some, World.tag, hl, List.find?_append]
  rw [List.find?_eq_none.2 fun τ hτ q => ?_, Option.none_or]
  obtain ⟨q1, q2, q3⟩ := of_decide_eq_true q
  have t1 : τ.dg.1 = d.1 := Digest.fst_of_near (Digest.near_of_held q3)
  rw [Digest.held, Digest.held, if_pos ho, if_pos (t1 ▸ ho)] at q3
  exact hn τ hτ q1 q2 q3
theorem Fit.grown (h : Fit name ρ k u w n S T) (a : w'.Tidy ρ) {l} (hl : w'.tags = l ++ w.tags) (hf : w'.fours = w.fours)
    (hn : ∀ τ ∈ l, τ.Leads → τ.echo.Tossed → ∀ τ' ∈ w.tags, τ'.party = τ.party → τ'.echo = τ.echo → τ'.dg ≠ τ.dg)
    (len : w.runs.length ≤ w'.runs.length) (up : ∀ c j t, Head w c j t → Head w' c j t)
    (back : ∀ c j t, Head w' c j t → c < w.runs.length → Head w c j t)
    (e1 : u'.notes.sent = u.notes.sent) (e2 : u'.moments = u.moments) (e3 : u'.totals = u.totals) (e4 : u'.gates = u.gates)
    (e5 : ∀ c < w.runs.length, u'.drawn.lookup c = u.drawn.lookup c)
    (rings : ∀ c j t, Head w' c j t → ∃ r x, u'.rings.lookup c = some r ∧ u'.drawn.lookup c = some x ∧ Good G r.source ∧
      r.source.slot = slotOf t ∧ r.two = (k.1.ring (slotOf t)).1 ∧ r.four = (k.1.ring (fourOf t)).1)
    (kept : ∀ c e y, u'.notes.kept.lookup (c, e) = some y → (e = 1 → c ∉ u.moments) ∧ ∃ x, u'.drawn.lookup c = some x ∧ (x e).1 = y.1)
    (held : ∀ c j t e, Head w' c j t → u'.notes.kept.lookup (c, e) = none → Head w c j t ∧ u.notes.kept.lookup (c, e) = none)
    (count : n + u'.notes.kept.countP (·.1.2 ≠ 3) ≤ 3 * u'.notes.made.length ∧ u'.notes.made.length ≤ ρ.nb)
    (leaders : u'.leads ≤ G.R ∧ ∃ L : Finset ℕ, #L ≤ u'.leads ∧ ∀ c, Leader w' c → c ∈ L) : Fit name ρ k u' w' n S T := by
  have mem {τ} (m : τ ∈ w.tags) : τ ∈ w'.tags := hl ▸ List.mem_append_right _ m
  have o : u'.notes.opened = u.notes.opened := by rw [Notes.opened, Notes.opened, e1]
  refine ⟨a, rings, e2 ▸ kept, fun c j t e hd he hk => ?_, fun i e d l' q => ?_, ⟨e2 ▸ h.once.1, fun c m => ?_⟩, leaders, fun c s q => ?_,
    e4 ▸ h.gates, count, h.sets, fun d g q => ?_⟩
  · obtain ⟨τ, m, q⟩ := h.held c j t e (held c j t _ hd hk).1 he (held c j t _ hd hk).2
    exact ⟨τ, mem m, q⟩
  · obtain ⟨a1, ⟨τ, m, b1, b2, b3⟩, a2, a3⟩ := h.sent i e d l' (e1 ▸ q)
    refine ⟨a1.mono len, ⟨τ, mem m, b1, b2, b3⟩, a2, fun he => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := a3 he
    refine ⟨c, c1, up _ _ _ c2, ?_⟩
    rw [e2, e5 c c2.lt]
    split_ifs at c3 ⊢ with hj
    swap; · exact c3
    obtain ⟨⟨f, v, f1, f2, f3⟩, c4⟩ := c3
    rw [Digest.under_of_ne he] at b3
    have hg := tossed he a2
    refine ⟨⟨f, v, f1, (coin_keep hl hj fun τ' m' q1 q2 q3 => ?_).trans f2, fun i hi c q1 q2 => ?_⟩, c4⟩
    · exact hn τ' m' (by rw [Tag.Leads, q3, q1]; exact hj) (q2 ▸ hg) τ m (b1.trans q1.symm) (b2.trans q2.symm) (b3.trans q3.symm)
    · rw [e5 c (a1 i c q1)]; exact f3 i hi c q1 (back _ _ _ q2 (a1 i c q1))
  · obtain ⟨j, t, q, r⟩ := h.once.2 c (e2 ▸ m)
    exact ⟨j, t, up _ _ _ q, r⟩
  · obtain ⟨q1, q2⟩ := h.totals c s (e3 ▸ q)
    exact ⟨q1.trans_le len, fun ⟨j, t, a, b⟩ => e2 ▸ q2 ⟨j, t, back _ _ _ a q1, b⟩⟩
  · simpa only [spotFour, o] using h.fours d g (hf ▸ q)
theorem Fit.level (h : Fit name ρ k u w n S T) (a : w'.Tidy ρ) (v : Level w w') {l} (hl : w'.tags = l ++ w.tags) (hf : w'.fours = w.fours)
    (hn : ∀ τ ∈ l, τ.Leads → τ.echo.Tossed → ∀ τ' ∈ w.tags, τ'.party = τ.party → τ'.echo = τ.echo → τ'.dg ≠ τ.dg) :
    Fit name ρ k u w' n S T :=
  h.grown a hl hf hn v.length.ge (fun _ _ _ => (v.head ..).2) (fun _ _ _ q _ => (v.head ..).1 q) rfl rfl rfl rfl (fun _ _ => rfl)
    (fun c j t q => h.rings c j t ((v.head ..).1 q)) h.kept (fun _ _ _ _ q r => ⟨(v.head ..).1 q, r⟩) h.count
    (by simpa only [v.leader] using h.leaders)
theorem Fit.moved {S' x W} (h : Fit name ρ k u w n S T) (o : Result (F := F) ρ S' x w W) (hx : ∀ j t, x ≠ .start j t) (v) :
    Fit name ρ k u (W v) n S T := by
  rcases o.kind with q | ⟨c, r, held, off, j, d, e, s, -, q, -, -, new⟩
  · obtain ⟨⟨l, hl, hn⟩, -⟩ := q v
    exact h.level (tidy_move h.tidy (o.move v)) (o.level hx v) hl (o.fours v) fun τ m a b => absurd ⟨a, b⟩ (hn τ m)
  · refine h.level (l := [_]) (tidy_move h.tidy (o.move v)) (o.level hx v) (q v).1 (o.fours v) fun τ m _ _ τ' m' a b z => ?_
    cases List.mem_singleton.1 m
    exact new τ' m' a b (congrArg Digest.rid z)
theorem slot_at {gate s} (hs : u.source D gate t = some s) :
    s.slot = slotOf (t.at (match s with | .string _ n => n | _ => 0)) ∧ fourOf (t.at (match s with | .string _ n => n | _ => 0)) = fourOf t ∧
      ∀ x m, s = .string x m → ∃ home, some (home, x, m) ∈ u.gates := by
  have held {home no} (e : ((u.gates[gate no]?.join.filter (·.1 = home)).map fun y => Source.string y.2.1 y.2.2) = some s) :
      ∃ a x n, s = .string x n ∧ some (a, x, n) ∈ u.gates := by
    obtain ⟨⟨a, x, n⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨a, x, n, rfl, List.mem_of_getElem? (Option.join_eq_some_iff.1 (Option.filter_eq_some_iff.1 e1).1)⟩
  obtain ⟨_ | _ | _⟩ := t <;> simp only [Book.source] at hs
  · split_ifs at hs; cases hs; exact ⟨rfl, rfl, nofun⟩
  · obtain ⟨a, x, n, rfl, m⟩ := held hs
    exact ⟨by simp [slotOf, Task.at, Task.moment, Source.slot], rfl, fun _ _ e => by cases e; exact ⟨a, m⟩⟩
  · split_ifs at hs
    obtain ⟨a, x, n, rfl, m⟩ := held hs
    exact ⟨by simp [slotOf, Task.at, Task.moment, Source.slot], rfl, fun _ _ e => by cases e; exact ⟨a, m⟩⟩
theorem Fit.begun {gate s t'} (h : Fit name ρ k u w n S T) (a : w'.Tidy ρ) (b : Began w w' j t') {l} (hl : w'.tags = l ++ w.tags)
    (hn : ∀ τ ∈ l, ¬ (τ.Leads ∧ τ.echo.Tossed)) (hf : w'.fours = w.fours) (hs : u.source D gate t = some s)
    (ht : t' = t.at (match s with | .string _ n => n | _ => 0)) {leads : Prop} {_ : Decidable leads}
    (hl' : leads ↔ (honest t.old).head? = some j ∧ t.to.isSome) (cap : ¬ (leads ∧ G.R ≤ u.leads)) (room : u.notes.made.length < ρ.nb)
    (o : Fin 4 → Pledge) (m) : Fit name ρ k { u with
      notes := { u.notes with made := (w.runs.length, m) :: u.notes.made
                              kept := .ofFn (fun e => ((w.runs.length, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
      rings := (w.runs.length, ⟨s, (k.1.ring s.slot).1, s.slot, (k.1.ring (fourOf t)).1⟩) :: u.rings
      drawn := (w.runs.length, fun e => ((o e).1, (o e).2.1)) :: u.drawn
      leads := if leads then u.leads + 1 else u.leads } w' n S T := by
  obtain ⟨s1, s2, s3⟩ := slot_at hs
  rw [← ht] at s1 s2
  have out : w.runs.length ∉ u.moments := fun m => let ⟨_, _, a, _⟩ := h.once.2 _ m; lt_irrefl _ a.lt
  have kept (c e) (q : c ≠ w.runs.length) : List.lookup (c, e) (.ofFn (fun e => ((w.runs.length, e), (o e).1, (o e).2.2)) ++
      u.notes.kept) = u.notes.kept.lookup (c, e) := by simp [look_cons, q]
  obtain ⟨cap', L, hL, mL⟩ := h.leaders
  refine h.grown a hl hf (fun τ m p q => absurd ⟨p, q⟩ (hn τ m)) (by rw [b.length]; omega) (fun _ _ _ q => (b.head ..).2 (.inl q))
    (fun _ _ _ q l => ((b.head ..).1 q).resolve_right fun z => l.ne z.1) rfl rfl rfl rfl (fun c l => by simp only [look_cons, if_neg l.ne])
    (fun c j' t'' q => ?_) (fun c e y q => ?_) (fun c j' t'' e q z => ?_) ⟨?_, room⟩ ⟨?_, if leads then insert w.runs.length L else L, ?_, ?_⟩
  · rcases (b.head ..).1 q with q | ⟨rfl, rfl, rfl⟩
    · simp only [look_cons, if_neg q.lt.ne]; exact h.rings c j' t'' q
    · refine ⟨_, _, List.lookup_cons_self, List.lookup_cons_self, ?_, s1, by rw [← s1], by rw [s2]⟩
      rcases s with _ | ⟨x, m⟩
      exacts [trivial, let ⟨home, q⟩ := s3 x m rfl; h.gates home x m q]
  · by_cases z : c = w.runs.length
    · subst z
      obtain rfl : ((o e).1, (o e).2.2) = y := by fin_cases e <;> simpa [look_cons] using q
      exact ⟨fun _ => out, _, List.lookup_cons_self, rfl⟩
    · simp only [look_cons, if_neg z]; exact h.kept c e y (kept c e z ▸ q)
  · rcases (b.head ..).1 q with q | ⟨rfl, -, -⟩
    · exact ⟨q, kept c e q.lt.ne ▸ z⟩
    · fin_cases e <;> simp [look_cons] at z
  · have := h.count.1
    simp only [List.countP_append, List.length_cons, List.ofFn_succ, List.ofFn_zero, List.countP_cons, List.countP_nil]
    simp only [ne_eq, decide_not] at this ⊢
    simp; omega
  · show (if leads then _ else _) ≤ _
    split_ifs with q
    exacts [by_contra fun z => cap ⟨q, by omega⟩, cap']
  · show _ ≤ if leads then _ else _
    split_ifs
    exacts [(card_insert_le _ _).trans (Nat.succ_le_succ hL), hL]
  · rintro c ⟨j', t'', q, z⟩
    rcases (b.head ..).1 q with q | ⟨rfl, rfl, rfl⟩
    · have := mL c ⟨j', t'', q, z⟩
      split_ifs
      exacts [mem_insert_of_mem this, this]
    · rw [ht, Chain.at_old, Chain.at_to] at z
      rw [if_pos (hl'.2 z)]; exact mem_insert_self ..
theorem Fit.passed (h : Fit name ρ k u w n S T) {e} (hs : (seenOf w)[c]? = some (j, d, e)) (hj : (honest d.1.old).head? = some j) :
    Fit name ρ k { u with
      gates := u.gates ++ [d.1.to.bind fun x => (u.totals.lookup c).map fun s => (x, s, u.moments.idxOf c)] } w n S T := by
  refine ⟨h.tidy, h.rings, h.kept, h.held, h.sent, h.once, h.leaders, h.totals, fun home s m q => ?_, h.count, h.sets, h.fours⟩
  refine (List.mem_append.1 q).elim (h.gates home s m) fun q => ?_
  obtain ⟨x, e1, q⟩ := Option.bind_eq_some_iff.1 (List.mem_singleton.1 q).symm
  obtain ⟨s', e2, q⟩ := Option.map_eq_some_iff.1 q
  cases q
  exact (List.idxOf_lt_length_of_mem ((h.totals c s e2).2 (Chain.leader hs hj (by rw [e1]; rfl)))).trans_le h.moments_le

theorem sent_old {K r} (hp : u.notes.Passes K j e d r) (he : e ≠ .four) (old : j ∈ d.1.old) {i} (hi : i ∈ e.pieces d.1 \ G.C) :
    u.notes.sent.lookup (i, e, d) = some (r.aux i) := by
  obtain ⟨d', q1, q2⟩ := hp.1 i hi
  have t1 : d'.1 = d.1 := Digest.fst_of_near (Digest.near_of_held q1)
  rw [Digest.held, Digest.held, if_pos old, if_pos (t1 ▸ old)] at q1
  rwa [q1, Digest.under_of_ne he] at q2
theorem Fit.summed (h : Fit name ρ k u w n S T) (hs : (seenOf w)[c]? = some (j, d, some .two)) {K r}
    (hp : u.notes.Passes K j .two d r) (old : j ∈ d.1.old) (s) : Fit name ρ k { u with totals := (c, s) :: u.totals } w n S T := by
  refine ⟨h.tidy, h.rings, h.kept, h.held, h.sent, h.once, h.leaders, fun c' s' q => ?_, h.gates, h.count, h.sets, h.fours⟩
  simp only [look_cons] at q
  split_ifs at q with z
  swap; · exact h.totals c' s' q
  subst z
  refine ⟨(Chain.head_seen hs).lt, fun ⟨j', t', a, b⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := a.unique (Chain.head_seen hs)
  obtain ⟨-, -, -, q⟩ := h.sent _ _ _ _ (sent_old hp nofun old (mem_of_head_honest b.1))
  obtain ⟨c'', c1, -, c3⟩ := q nofun
  rw [if_pos b.1] at c3
  cases c1.symm.trans (Chain.Tame.echo h.tidy hs).2.1
  exact c3.2 rfl b.2
theorem forced_eq (hk : ∀ i, Bound (k.1.ring i)) {i r} (hp : u.notes.Passes (k.1.ring i).1 j e d r) (hu : e = .four ∨ j ∈ d.1.old) :
    ∑ x ∈ e.pieces d.1, piece (r.aux x) = ∑ x ∈ e.pieces d.1 \ G.C, piece (r.aux x) + forced k i e d := by
  rw [← sum_sdiff (inter_subset_left (s₂ := G.C)), sdiff_inter_self_left]
  refine congrArg _ (sum_congr rfl fun x hx => ?_)
  obtain ⟨y, k1, k2⟩ := hp.2 hu x (mem_inter.1 hx).1
  rw [← hk i x (mem_inter.1 hx).2 _ _ _ k2, piece, piece, k1, List.take_of_length_le (Digits.list_length y).le]
theorem Fit.point (hG : G.Ok) (hk : ∀ i, Bound (k.1.ring i)) (h : Fit name ρ k u w n S T) (hs : (seenOf w)[c]? = some (j, d, some e))
    (he : e ≠ .four) (old : j ∈ d.1.old) {r} (hp : u.notes.Passes (k.1.ring (slotOf d.1)).1 j e d r) :
    ∃ v, S (name d.near, e, ∑ i ∈ e.pieces d.1, piece (r.aux i)) = some v ∧ w.coin e d = v.1 ∧
      ((honest d.1.old).head?.bind (w.tag e d)).isSome := by
  have pe : e.pieces d.1 = d.1.old := by cases e <;> first | rfl | exact absurd rfl he
  obtain ⟨i, hi⟩ := exists_head_honest (Task.old_honest hG (Chain.Tame.ok h.tidy (Chain.head_seen hs)).1)
  have hm := mem_of_head_honest hi
  obtain ⟨-, ⟨τ, m, t1, t2, t3⟩, -, q⟩ := h.sent _ _ _ _ (sent_old hp he old (pe ▸ hm))
  obtain ⟨_, -, -, q⟩ := q he
  rw [if_pos hi] at q
  obtain ⟨⟨f, v, f1, f2, f3⟩, -⟩ := q
  refine ⟨v, Eq.trans (congrArg S ?_) f1, f2, ?_⟩
  · rw [forced_eq hk hp (.inr old), pe, ← add_sum_erase _ _ hm]
    refine congrArg (fun z => (_, _, _ + z + _)) (sum_congr rfl fun x hx => ?_)
    obtain ⟨-, -, -, q⟩ := h.sent _ _ _ _ (sent_old hp he old (pe ▸ (mem_erase.1 hx).2))
    obtain ⟨c', c1, c2, q⟩ := q he
    rw [if_neg fun z => (mem_erase.1 hx).1 (Option.some.inj (z.symm.trans hi))] at q
    obtain ⟨y, y1, y2⟩ := q
    obtain ⟨y', y3, y4⟩ := f3 x hx c' c1 c2
    cases y1.symm.trans y3
    exact y2.symm.trans y4
  · rw [hi, Option.bind_some]
    exact World.isSome_tag.2 ⟨τ, m, t1, t2, by rw [← t3, Digest.under_of_ne he]⟩
theorem four_point (hk : ∀ i, Bound (k.1.ring i)) {r} (hp : u.notes.Passes (k.1.ring (fourOf d.1)).1 j .four d r) :
    (∀ i ∈ d.1.new \ G.C, (u.notes.opened.lookup (i, .four, d.near)).isSome) ∧
      (name d.near, Echo.four, ∑ i ∈ Echo.four.pieces d.1, piece (r.aux i)) = spotFour name k u d.near := by
  have o (i) (hi : i ∈ d.1.new \ G.C) : u.notes.opened.lookup (i, .four, d.near) = some (piece (r.aux i)) := by
    obtain ⟨d', q1, q2⟩ := hp.1 i hi
    rw [Digest.under_of_held (.inl rfl) q1, Digest.under_four] at q2
    rw [Notes.opened, Maj.Com.lookup_map, q2]; rfl
  refine ⟨fun i hi => by rw [o i hi]; rfl, ?_⟩
  rw [forced_eq hk hp (.inl rfl), spotFour]
  simp only [Digest.near_fst]
  refine congrArg (fun z => (_, _, z)) (congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [o i hi]; rfl) ?_)
  simp only [forced, Digest.near_fst]
  exact sum_congr rfl fun i hi => by rw [Digest.aux_of_near (d := d) (d' := d.near) (by simp) (mem_inter.1 hi).1]
theorem Fit.named (h : Fit name ρ k u w n S T) {g v} (a : (w.withFour d g).Tidy ρ)
    (full : ∀ i ∈ d.1.new \ G.C, (u.notes.opened.lookup (i, .four, d.near)).isSome) (hv : T (spotFour name k u d.near) = some v)
    (hg : v.2 = g) : Fit name ρ k u (w.withFour d g) n S T := by
  refine ⟨a, h.rings, h.kept, h.held, h.sent, h.once, h.leaders, h.totals, h.gates, h.count, h.sets, fun d' g' q => ?_⟩
  rw [World.withFour, look_cons] at q
  split_ifs at q with z
  · cases q; subst z; exact ⟨by simpa using full, v, hv, hg⟩
  · exact h.fours d' g' q

theorem count_filter {l : List ((ℕ × Fin 4) × Piece × Bits)} {x y} (h : l.lookup x = some y) (hx : x.2 ≠ 3) :
    (l.filter (·.1 ≠ x)).countP (·.1.2 ≠ 3) + 1 ≤ l.countP (·.1.2 ≠ 3) := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  have m (l : List ((ℕ × Fin 4) × Piece × Bits)) : (l.filter (·.1 ≠ x)).countP (·.1.2 ≠ 3) ≤ l.countP (·.1.2 ≠ 3) :=
    List.filter_sublist.countP_le
  have := m l₁; have := m l₂
  simp only [List.filter_append, List.filter_cons, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, List.countP_append,
    List.countP_cons, hx, not_false_eq_true, decide_true, if_true] at *
  omega
theorem number_inj {e e' : Echo} (h : e.Tossed) (h' : e' ≠ .final) (q : number e = number e') : e = e' := by
  rcases h with rfl | rfl | rfl <;> cases e' <;> first | rfl | exact absurd rfl h' | cases q
theorem Fit.opens {y y' S' n' l} (h : Fit name ρ k u w n S T) (hs : (seenOf w)[c]? = some (j, d, some e))
    (hj : j ∈ e.pieces (d.under e).1) (hu : u.notes.opened.lookup (j, e, d.under e) = none)
    (hy : u.notes.kept.lookup (c, number e) = some y) (grow : ∀ p v, S p = some v → S' p = some v)
    (sets : ∃ P : List (Point G), P.length ≤ n' ∧ ∀ p v, S' p = some v → p ∈ P ∧ p.2.1 ≠ .four) (hn : n' = n ∨ n' = n + 1 ∧ e.Tossed)
    (hl : l = u.moments ∧ ¬ (e = .two ∧ Leader w c) ∨ l = u.moments ++ [c] ∧ e = .two ∧ Leader w c)
    (new : e ≠ .four → if (honest d.1.old).head? = some j then Led name k u w S' j e d (LatticeCommit.opening y') else y' = y) :
    Fit name ρ k (opened u c j e (d.under e) y' l) w n' S' T := by
  obtain ⟨a, ha, rfl, rfl, q⟩ := seen_some hs
  obtain ⟨⟨e', kk⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨left, -, hW, -, -, hT⟩ := h.tidy.waits a (List.mem_of_getElem? ha) _ kk hw
  have hg := (hW.late e rfl).1
  obtain ⟨τ, m, t1, t2, t3⟩ := World.isSome_tag.1 (hT e rfl (Echo.pieces_subset hg _ (by simpa using hj)))
  obtain ⟨-, n1, old, -⟩ := Chain.Tame.echo h.tidy hs
  have hu' : e = .four ∨ a.party ∈ a.dg.1.old := by
    rw [Digest.under_fst] at hj; cases e <;> first | exact .inl rfl | exact .inr hj
  have sub {x} (q : x ∈ u.moments) : x ∈ l := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [q, List.mem_append_left _ q]
  have o : (opened u c a.party e (a.dg.under e) y' l).notes.opened = ((a.party, e, a.dg.under e), y'.1) :: u.notes.opened := by
    rw [← piece_opening y']; rfl
  refine ⟨h.tidy, h.rings, fun c' x z q => ⟨fun hx q' => ?_, (h.kept c' x z (kept_opened q).2).2⟩, fun c' j' t' e' hd he q => ?_,
    fun i e' d' l' q => ?_, ?_, h.leaders, fun c' s q => ⟨(h.totals c' s q).1, fun z => sub ((h.totals c' s q).2 z)⟩, h.gates,
    ⟨?_, h.count.2⟩, sets, fun d' g q => ?_⟩
  · rcases hl with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact (h.kept c' x z (kept_opened q).2).1 hx q'
    · refine (List.mem_append.1 q').elim ((h.kept c' x z (kept_opened q).2).1 hx) fun q' => (kept_opened q).1 ?_
      rw [List.mem_singleton.1 q', hx]; rfl
  · simp only [opened, look_filter] at q
    split_ifs at q with z
    swap; · exact h.held c' j' t' e' hd he q
    obtain ⟨rfl, z'⟩ := Prod.mk.inj z
    obtain rfl := number_inj he hg z'
    obtain ⟨rfl, -⟩ := hd.unique (Chain.head_seen hs)
    refine ⟨τ, m, t1, t2, ?_⟩
    have := Digest.under_of_held hu' t3
    rw [Digest.under_of_ne he.ne_four, Digest.under_of_ne he.ne_four] at this
    rw [this, n1]
  · simp only [opened, look_cons] at q
    split_ifs at q with z
    · cases z; cases q
      refine ⟨fun i x q => old i x ?_, ⟨τ, m, t1, t2, Digest.under_of_held hu' t3⟩, hg, fun he => ?_⟩
      · have e1 (d : Digest G) : nonce d i = (d.2.getLast?.map (·.nonces i)).bind (·.getLeft?) := by rw [nonce, Option.bind_map]; rfl
        rwa [e1, Digest.nonce_of_near (Digest.under_near ..), ← e1] at q
      · rw [Digest.under_of_ne he]
        refine ⟨c, n1, Chain.head_seen hs, ?_⟩
        have := new he
        split_ifs at this ⊢ with z
        · refine ⟨this, fun q1 q2 => ?_⟩
          rcases hl with ⟨-, b⟩ | ⟨rfl, -⟩
          exacts [absurd ⟨q1, Chain.leader hs z q2⟩ b, List.mem_append_right _ (List.mem_singleton_self _)]
        · rw [this, piece_opening]; exact (h.kept c _ y hy).2
    · obtain ⟨a1, a2, a3, a4⟩ := h.sent i e' d' l' q
      refine ⟨a1, a2, a3, fun he => ?_⟩
      obtain ⟨c', c1, c2, c3⟩ := a4 he
      refine ⟨c', c1, c2, ?_⟩
      split_ifs at c3 ⊢
      exacts [let ⟨⟨f, v, f1, f2⟩, b⟩ := c3; ⟨⟨f, v, grow _ _ f1, f2⟩, fun p q => sub (b p q)⟩, c3]
  · rcases hl with ⟨rfl, -⟩ | ⟨rfl, rfl, b⟩
    · exact h.once
    · exact ⟨List.nodup_append.2 ⟨h.once.1, List.nodup_singleton _, fun x hx z hz q =>
        (h.kept c 1 y hy).1 rfl (List.mem_singleton.1 hz ▸ q ▸ hx)⟩,
        fun x hx => (List.mem_append.1 hx).elim (h.once.2 x) fun q => List.mem_singleton.1 q ▸ b⟩
  · have := h.count.1
    have le : (u.notes.kept.filter (·.1 ≠ (c, number e))).countP (·.1.2 ≠ 3) ≤ u.notes.kept.countP (·.1.2 ≠ 3) :=
      List.filter_sublist.countP_le
    rcases hn with rfl | ⟨rfl, he⟩
    · exact le_trans (Nat.add_le_add_left le _) this
    · have := count_filter hy (by rcases he with rfl | rfl | rfl <;> simp [number])
      show n + 1 + (u.notes.kept.filter _).countP _ ≤ 3 * u.notes.made.length
      omega
  · obtain ⟨f1, v, f2, f3⟩ := h.fours d' g q
    have same (i) (hi : i ∈ d'.1.new \ G.C) : (opened u c a.party e (a.dg.under e) y' l).notes.opened.lookup (i, .four, d') =
        u.notes.opened.lookup (i, .four, d') := by
      rw [o, look_cons, if_neg fun z => by have := f1 i hi; rw [z, hu] at this; cases this]
    refine ⟨fun i hi => same i hi ▸ f1 i hi, v, Eq.trans (congrArg T ?_) f2, f3⟩
    exact congrArg (fun z => (_, _, z + _)) (sum_congr rfl fun i hi => by rw [same i hi])
end MoulinUnaided.Whole.CrsLayer.Land
