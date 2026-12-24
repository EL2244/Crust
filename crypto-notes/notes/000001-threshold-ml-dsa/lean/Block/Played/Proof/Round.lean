import Block.Played.Statement.Engine
import Block.Joined.Proof.Path.Enter
/-! # The rounds of a session with corrupt parties -/
open _root_.Common Common.Coin MoulinBlock.Engine MoulinBlock.Engine.Witness MoulinBlock.Engine.Witness.Enter
open MoulinBlock.Engine.Witness.Enter.At (Grown landed_eq near_task play_start mid_four play_gate)
noncomputable section
namespace Block.Played
open Classical Finset
open Moulin.Engine (Setup Party Dealt Coin Tossed honest family)
variable {G : Setup} {F : Face G} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {w w₀ : World G} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ} {l : Tossed G} {α β : Type}

theorem crowd_nodup (t : Task G) : (crowd t).Nodup :=
  List.nodup_append.2 ⟨sort_nodup _ _, sort_nodup _ _, fun a ha b hb e => by simp [honest] at ha hb; exact hb.1.2 (e ▸ ha.1)⟩
theorem mem_crowd {t : Task G} {j} : j ∈ crowd t ↔ j ∈ (t.old ∪ t.new) \ G.C := by simp [crowd, honest]; tauto
theorem place_in {t : Task G} {j} (h : j ∈ (t.old ∪ t.new) \ G.C) : ∃ c : ℕ, (crowd t)[c]? = some j :=
  List.mem_iff_getElem?.1 (mem_crowd.2 h)
theorem place_ne {t : Task G} {c c' : ℕ} {j j'} (h : (crowd t)[c]? = some j) (h' : (crowd t)[c']? = some j') (hc : c' ≠ c) : j' ≠ j := by
  rintro rfl
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 h'
  exact hc ((crowd_nodup t).getElem_inj_iff.1 (e2.trans e1.symm))
theorem mem_of_hops {p : PartyProg G α} {r : Stop G α} (h : Hops p r) : r ∈ (lawD false (upTo p)).support := by
  rw [lawD_eq]
  induction h with
  | ret a => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | coin i _ ih => exact (PMF.mem_support_bind_iff _ _ _).2 ⟨i, PMF.mem_support_uniformOfFintype i, ih⟩
  | draw z hz _ ih => exact (PMF.mem_support_bind_iff _ _ _).2 ⟨z, hz, ih⟩
  | fly m k => exact (PMF.mem_support_pure_iff _ _).2 rfl
/-- What a start or a reply does to the list of runs. -/
def Step (o : ℕ) (t : Task G) : Move F → World G → World G → Prop
  | .start j t', w, w' => t' = t ∧ ∃ i b, w.runs.length = o + i ∧ (crowd t)[i]? = some j ∧ w'.runs = w.runs ++ [b] ∧ b.dg.2 = []
  | .reply c .., w, w' => ∃ i a b, c = o + i ∧ w.runs[c]? = some a ∧ (crowd t)[i]? = some a.party ∧ a.dg.1 = t ∧
      w'.runs = w.runs.set c b ∧ b.dg.2 ≠ []
  | _, _, _ => False
/-- A path of a relay that also draws. -/
inductive Path (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ) (ρ : Rules G) (s : Crs G)
    (ok : Move F → World G → World G → Prop) {α : Type} : Player F α → World G × Tossed G → α → World G × Tossed G → Prop
  | ret (a st) : Path H U base coins ρ s ok (.ret a) st a st
  | draw {γ : Type} {μ : PMF γ} {k st a st'} (b : γ) : b ∈ μ.support → Path H U base coins ρ s ok (k b) st a st' → Path H U base coins ρ s ok (.draw μ k) st a st'
  | ask {x k st y st' a st''} : ok x st.1 st'.1 → Can H U base coins ρ s (Coin.call x) st y st' → Path H U base coins ρ s ok (k y) st' a st'' →
      Path H U base coins ρ s ok (.ask x k) st a st''
variable {ok : Move F → World G → World G → Prop}
theorem Path.bind {p : Player F α} {f : α → Player F β} {st a st' b st''} (h : Path H U base coins ρ s ok p st a st')
    (h' : Path H U base coins ρ s ok (f a) st' b st'') : Path H U base coins ρ s ok (p >>= f) st b st'' := by
  induction h with
  | ret => exact h'
  | draw b hb _ ih => exact .draw b hb (ih h')
  | ask h1 h2 _ ih => exact .ask h1 h2 (ih h')
theorem Path.of {p : Relay F α} {st a st'} (h : Trace H U base coins ρ s ok p st a st') : Path H U base coins ρ s ok (ofCoins p) st a st' := by
  induction h with
  | ret => exact .ret ..
  | ask h1 h2 _ ih => exact .ask h1 h2 ih
theorem Path.onward {D : Scene G} {p} {r : Party G → Stand G} {st} (h : ∀ j ∈ (D.t.old ∪ D.t.new) ∩ G.C, r j ∈ (lawD false (p j)).support) :
    Path H U base coins ρ s ok (onward F D p) st (fun j => if j ∈ (D.t.old ∪ D.t.new) ∩ G.C then r j else .inl none) st := by
  refine .draw _ ?_ (.ret ..)
  rw [lawD_eq, mem_support_family]
  intro j
  split_ifs with q
  · rw [← lawD_eq]; exact h j q
  · exact (PMF.mem_support_pure_iff _ _).2 rfl

section
variable {c : ℕ} {a : Run G} {e : Option Echo} {k : Got G → Steps G (Kept G)} {b : Common G}
  {held : Fin 728 → Cell → Moulin.Engine.Fq} {r : Stop G (Option (Kept G))} (hU : Tosses H U base coins)
include hU in
theorem play_reply (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : a.rest = none)
    (hn : a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ n ∈ e, ∀ j ∈ n.senders a.dg.1 \ G.C, (sealsAt w n a.dg j).isSome) {g}
    (h4 : e = some .four → w.fours.lookup a.dg.near = none ∧ l = [] ∨ w.fours.lookup a.dg.near = some g) {giv off}
    (hg : giv = if e = some .one then off + ∑ i ∈ a.dg.1.old \ G.C, (sealsAt w .one a.dg i).elim 0 (·.1 a.party) else a.given)
    (hk : Hops (k ⟨b.body, held, giv, w.coin (e.getD .final) a.dg, if e = some .four then g else 0, none⟩).run r)
    (hne : r ≠ .inl none) : ∃ (y : Seen G) (f l' : _), y.elim {} (·.1) = (sentOf r).body ∧
      (if e = some .four then f.lookup a.dg.near = some g ∧
        (f = w.fours ∧ l' = l ∨ f = (a.dg.near, g) :: w.fours ∧ l = [] ∧ l'.length = 1) else f = w.fours ∧ l' = l) ∧
      Can H U base coins ρ s (Coin.call (Move.reply c b held off)) (w, l) y ({ w with
        runs := w.runs.set c (landed (replied a b giv) r), tags := tagged (replied a b giv) r ++ w.tags, fours := f }, l') := by
  have e1 : (if e = some Echo.one then off + ∑ i ∈ a.dg.1.old \ G.C,
      (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given) = giv := by
    rw [hg]
    refine ite_congr rfl (fun he => congrArg _ (sum_congr rfl fun i hi => ?_)) fun _ => rfl
    rw [← sealsAt_near (hT .one he i (sdiff_subset_sdiff subset_union_left subset_rfl hi))]
    cases w.nearTag .one a.dg i <;> rfl
  have e2 : (if a.dg.2 = [] then (real (F := F) ρ s).read w a b else a.rest) = none := by
    rw [hr]; exact ite_self _
  have pass : (a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length) ∧
      ∀ n ∈ e, w.Tests a.party n a.dg := ⟨hn, fun n he => World.Tagged.tests (fun j hj => sealsAt_tag (hT n he j hj)) _⟩
  by_cases h : e = some .four
  · obtain ⟨f, l', hf, p⟩ := mid_four (ρ := ρ) (s := s) hU (h4 h)
    obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := { w with fours := f })
      (a := replied a b giv) hk hne
    refine ⟨y, f, l', hy, by rwa [if_pos h], can_call fun z₀ hz => ?_⟩
    replace hm := hm (coins z₀ (l' ++ base z₀))
    simp only [answer, ha, hw]
    rw [if_pos pass, if_pos h]
    refine mid_bind (p z₀ hz) ?_
    rw [if_pos h] at hm
    subst h
    simp only [reduceCtorEq, Option.some.injEq, if_false] at e1 ⊢
    have e3 : (if a.dg.2 = [] then (real (F := F) ρ s).read { w with fours := f } a b else a.rest) = none := e2
    rw [e3, e1]
    exact hw ▸ hm
  · obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := w) (a := replied a b giv) hk hne
    refine ⟨y, w.fours, l, hy, by rw [if_neg h]; exact ⟨rfl, rfl⟩, can_call fun z₀ _ => ?_⟩
    replace hm := hm (coins z₀ (l ++ base z₀))
    simp only [answer, ha, hw]
    rw [if_pos pass, if_neg h]
    rw [if_neg h] at hm
    simp only [pure_bind, e1, e2]
    exact hw ▸ hm
end
structure Table (w₀ : World G) (t : Task G) (cs : List (Common G)) (giv : Party G → Dealt) (r : Party G → Stop G (Option (Kept G)))
    (z : (Party G → Seen G) × (Party G → Stand G)) (l : Tossed G) (w : World G) : Prop where
  grown : Grown w₀ t (crowd t).length w l
  fresh : cs.length ≤ 2 → w.fours = w₀.fours ∧ l = []
  seat : ∀ c j, (crowd t)[c]? = some j → Placed (t, cs) (giv j) (r j) (z.1 j) w (w₀.runs.length + c) j
  own : ∀ j ∈ (t.old ∪ t.new) ∩ G.C, z.2 j = r j
variable (hU : Tosses H U base coins)
include hU in
theorem play_round {D : Scene G} {n cs giv r r' z l w g h} (hh : (D.t.old.sort (· ≤ ·)).head? = some h) (hh₁ : (honest D.t.old).head? = some h)
    (h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ D.t) (B : Table w₀ D.t cs giv r z l w)
    (hr : ∀ j ∈ D.t.old ∪ D.t.new, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt D.t n j cs.length ∧ Deaf (j ∈ D.t.old) m.echo k ∧
      Hops (k (relay D.t D.L g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none) (i₀) :
    ∃ b z' l' w', Path H U base coins ρ s (Step w₀.runs.length D.t) (round F D w₀.runs.length z i₀) (w, l) z' (w', l') ∧
      Table w₀ D.t (b :: cs) (fun j => if cs.length = 1 then (relay D.t D.L g (fun i => sentOf (r i)) j).given else giv j) r' z' l' w' := by
  obtain ⟨s₀, t, L, _, _, _, _⟩ := D
  obtain ⟨y, own⟩ := z
  dsimp only at hh hh₁ h₀ B hr ⊢
  let m (j : Party G) : Body G := if j ∈ G.C then (message (own j)).body else (y j).elim {} (·.1)
  have hb : ∀ j ∈ t.old ∪ t.new, m j = (sentOf (r j)).body := fun j hj => by
    by_cases q : j ∈ G.C
    · exact (if_pos q).trans (congrArg (fun x => (message x).body) (B.own j (mem_inter.2 ⟨hj, q⟩)))
    · exact (if_neg q).trans ((place_in (mem_sdiff.2 ⟨hj, q⟩)).elim fun c hc => (B.seat c j hc).2.1)
  have mark : ∀ e j j', echoAt t n j cs.length = some e → j' ∈ e.senders t \ G.C →
      sealsAt w e (t, cs) j' = some ((sentOf (r j')).dealing, (sentOf (r j')).coin) := by
    intro e j j' hn hj'
    obtain ⟨c, hc⟩ := place_in (sdiff_subset_sdiff (senders_sub t e) subset_rfl hj')
    obtain ⟨m, k, e', hm, -⟩ := hr j' (senders_sub t e (mem_sdiff.1 hj').1)
    obtain ⟨-, -, h1⟩ := B.seat c j' hc
    rw [echoAt_spec hn j' (mem_sdiff.1 hj').1] at hm
    rw [e'] at h1 ⊢
    exact h1 e hm (mem_sdiff.1 hj').1
  have hh' : h ∈ t.old \ G.C := (mem_sort _).1 (List.mem_of_mem_head? hh₁)
  have none0 : w₀.fours.lookup (Digest.near (t, cs)) = none := List.lookup_eq_none_iff.2 fun x hx => by
    simpa using fun e : Digest.near (t, cs) = x.1 => h₀ x hx (e ▸ near_task _)
  set o := w₀.runs.length
  let b : Common G := ⟨common t L m, fun i => if i ∈ crowd t then .inl (o + (crowd t).idxOf i) else .inr 0, fun _ => [], 0⟩
  refine Exists.elim (At.play_roll (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (ok := Step o t)
    (crowd_nodup t) none (fun c j => Coin.call (Move.reply (o + c) b (held t L m j) (∑ i ∈ t.old ∩ G.C, (message (own i)).dealing j)))
    (fun c st => Grown w₀ t (crowd t).length st.1 st.2 ∧ True ∧
      (∀ c' ≥ o + c, st.1.runs[c']? = w.runs[c']?) ∧ (∀ e (d : Digest G) j, d.2.length ≤ cs.length → sealsAt st.1 e d j = sealsAt w e d j) ∧
      (cs.length < 2 → st.1.fours = w₀.fours ∧ st.2 = []) ∧ (cs.length = 2 → st.1.fours = w₀.fours ∧ st.2 = [] ∨
        st.1.fours.lookup (Digest.near (t, cs)) = some g))
    (fun c y' st => ∀ j, (crowd t)[c]? = some j → Placed (t, b :: cs)
      (if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st.1 (o + c) j)
    (st := (w, l)) ?_ ⟨B.grown, trivial, fun _ _ => rfl, fun _ _ _ _ => rfl, fun h => B.fresh h.le,
      fun h => .inl (B.fresh h.le)⟩) ?_
  rotate_right
  · rintro y' ⟨⟨w', l'⟩, h1, ⟨i1, i2, -, i4, i3, -⟩, h3⟩
    refine ⟨b, (y', _), l', w', (Path.of h1).bind ((Path.onward (r := r') fun j hj => ?_).bind (.ret ..)),
      ⟨i1, fun hl => i3 (by simpa using hl), fun c j hc => h3 c j hc j hc, fun j hj => if_pos hj⟩⟩
    obtain ⟨m', k, e, -, -, hk, -⟩ := hr j (mem_inter.1 hj).1
    let x := relay t L g (fun i => sentOf (r i)) j
    dsimp only
    rw [show own j = _ from (B.own j hj).trans e, Sum.elim_inr, lawD_bind, PMF.mem_support_bind_iff]
    refine ⟨(x.given, x.coin, x.g), by rw [lawD_unif]; exact PMF.mem_support_uniformOfFintype _, mem_of_hops ?_⟩
    refine (congrArg (fun x => Hops (k x) (r' j)) ?_).mpr hk
    rw [relay, Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, rfl, rfl⟩
  rintro c j ⟨w₁, l₁⟩ hc ⟨i1, i2, i3, i4', i5, i6⟩
  have i4 (e j) := i4' e (t, cs) j le_rfl
  have hj := (mem_sdiff.1 (mem_crowd.1 (List.mem_of_getElem? hc))).1
  obtain ⟨m', k, e, hm, hd, hk, hne⟩ := hr j hj
  obtain ⟨⟨a, ha, rfl, hdg, hrest, hgiv⟩, -⟩ := B.seat c _ hc
  have hlen (d : Digest G) (hd : d.2.length ≤ cs.length) : d.near ≠ Digest.near (t, b :: cs) := fun h => by
    have := Digest.length_of_near h; simp only [List.length_cons] at this; omega
  rw [e, ← i3 (o + c) le_rfl] at ha
  obtain ⟨seat, dg, x, first, rest, given, wait, kept⟩ := a
  dsimp only at *
  subst hdg hrest hgiv
  refine Exists.elim (play_reply (ρ := ρ) (s := s) hU (l := l₁) (g := g) (off := ∑ i ∈ t.old ∩ G.C, (message (own i)).dealing seat)
    (b := b) (held := held t L m seat) (r := r' seat)
    (giv := if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) seat).given else giv seat) ha rfl rfl
    (fun _ => ⟨?_, fun j i hi => ?_⟩) (fun n hn j hj => ?_) (fun h4 => (i6 (echoAt_four (hm ▸ h4))).imp_left
      fun q => ⟨(congrArg (List.lookup _) q.1).trans none0, q.2⟩) ?_ ?_ hne) ?_
  rotate_right
  · rintro y' ⟨f, l', p2, p4, p1⟩
    have hcl : o + c < w₁.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨y', _, .call ⟨c, _, _, rfl, ha, hc, rfl, rfl, by rw [(landed_eq ..).2]; exact nofun⟩ p1, ⟨⟨by simp [i1.len], fun c' hc' => ?_, i1.passed, fun x hx => ?_, ?_⟩, i2, fun c' hc' => ?_, fun e d j hd => (sealsAt_other (.inr (hlen d hd)) _ _).trans (i4' e d j hd),
      fun h => ?_, fun h => ?_⟩, fun j hj => ?_, fun c' hc' y' hq j hj => (hq j hj).keep ?_
        fun e => sealsAt_other (.inl (place_ne hc hj hc'.ne)) _ _⟩
    · dsimp only; rw [List.getElem?_set_ne (by omega), i1.low c' hc']
    · split_ifs at p4
      · rcases p4.2 with q | q <;> rw [q.1] at hx
        · exact i1.fours x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [.inr (near_task _), i1.fours x hx]
      · exact i1.fours x (p4.1 ▸ hx)
    · by_cases h4 : m'.echo = some .four
      · rw [if_pos h4] at p4
        rcases p4.2 with q | q
        · exact q.2 ▸ i1.few
        · have : t.to.isSome := by rw [hm, echoAt] at h4; split_ifs at h4 <;> simp_all
          exact q.2.2.trans_le (if_pos this).ge
      · rw [if_neg h4] at p4; exact p4.2 ▸ i1.few
    · dsimp only; rw [List.getElem?_set_ne (by omega), i3 c' (by omega)]
    · rw [if_neg fun h4 => by have := echoAt_four (hm ▸ h4); omega] at p4
      exact p4.1 ▸ p4.2 ▸ i5 h
    · split_ifs at p4
      · exact .inr p4.1
      · exact p4.1 ▸ p4.2 ▸ i6 h
    · obtain rfl := Option.some.inj (hc.symm.trans hj)
      exact ⟨⟨_, by dsimp only; rw [List.getElem?_set_self hcl], rfl, rfl, rfl, rfl⟩, p2, marks_tagged _ _ _ _⟩
    · dsimp only; rw [List.getElem?_set_ne (by omega)]
  · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
    simp [b, landed, ← h2, (crowd_nodup t).idxOf_getElem]
  · simp only [b] at hi
    split at hi
    · cases hi; rw [i1.len]; exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 ‹_›) _
    · cases hi
  · show (sealsAt w₁ n (t, cs) j).isSome
    rw [i4, mark n seat j (hm ▸ hn) hj]; rfl
  · show _ = if m'.echo = some .one then _ + ∑ i ∈ t.old \ G.C, (sealsAt w₁ .one (t, cs) i).elim 0 (·.1 seat) else giv seat
    simp only [hm, echoAt_one]
    split
    · refine (sum_inter_add_sum_sdiff t.old G.C _).symm.trans (congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_))
      · rw [show own i = r i from B.own i (inter_subset_inter subset_union_left subset_rfl hi)]; rfl
      · rw [i4, mark .one seat i (echoAt_one.2 ‹_›) (sdiff_subset_sdiff subset_union_left subset_rfl hi)]; rfl
    · rfl
  · have := hd.apply (relay t L g (fun i => sentOf (r i)) seat) (c := w₁.coin (m'.echo.getD .final) (t, cs))
      (x := if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) seat).given else giv seat)
      (fun h => if_pos (echoAt_one.1 (hm ▸ h))) fun h1 h2 h3 => by
        obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
        have q := sealsAt_some ((i4 e' h).trans (mark e' seat h (hm ▸ hn) (sdiff_subset_sdiff (old_senders fun x => h3 (x ▸ hn)) subset_rfl hh')))
        obtain ⟨τ, hτ, q⟩ := Option.map_eq_some_iff.1 q
        have q' : τ.coin = (sentOf (r h)).coin := congrArg Prod.snd q
        simp [World.coin, hh₁, hh, relay, e, hn, hτ, q', show (sentOf (.inr (m', k))).echo = m'.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' seat)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, by simp [relay, e, sentOf], rfl⟩
end Block.Played
