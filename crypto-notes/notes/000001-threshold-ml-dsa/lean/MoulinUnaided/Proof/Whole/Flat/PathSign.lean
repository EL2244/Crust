import MoulinUnaided.Proof.Box.CalmBatchServe
import MoulinUnaided.Proof.Whole.Channels.LateWitSignEntry
import MoulinUnaided.Proof.Whole.Channels.WitSignNum
import MoulinUnaided.Proof.Whole.Committees.PlayLowTop
import MoulinUnaided.Proof.Whole.Flat.PathSignState
open Moulin.Proof.Late.Wit.Carry Moulin.Proof.Wit MoulinUnaided MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Layout MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Late.Wit.Few.Even
open Classical Finset Function MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Task Common Point Val Echo Piece scene)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Calm
open MoulinUnaided.Box.Wit (key1 ones)
open MoulinUnaided.Box.More (Unfixed table49 c49)
open Moulin.Proof.Wit (cells pattern strOf)
open MoulinUnaided.Layout (liveFrom unlisted tiesOf gateIx)
open MoulinUnaided.Proof.Names
open Moulin.Proof.Late.Wit.Later
open Moulin.Proof.Late.Wit.Carry (opening_sum shared_at spot two_piece)
open MoulinUnaided.Whole.PadLayer (vec)

open MoulinUnaided.Whole.Pairwise (Drawn)
theorem signPath [Unfixed] : SignPath := by
  intro G k ρ₀ w m' dr F h2 hn hB hN a₀ ha b₀ hb lt m
  let P : Finset (Party G) := {a₀, b₀}
  have ok := F.ok
  have cap := F.caps.2.2.2
  have ne : a₀ ≠ b₀ := lt.ne
  have sub : P ⊆ G.on ρ₀ := insert_subset ha (singleton_subset_iff.2 hb)
  have two : #P = 2 := card_pair ne
  have h0 : a₀ ∈ P := mem_insert_self _ _
  have h1 : b₀ ∈ P := mem_insert_of_mem (mem_singleton_self _)
  have apart : Disjoint P G.C := F.apart.mono_left sub
  have least : Least P a₀ := fun i hi => (mem_insert.1 hi).elim (·.ge) fun e => mem_singleton.1 e ▸ lt.le
  have leads : lead P = some a₀ := by
    obtain ⟨h, e, hh, l⟩ := lead_of_apart apart ⟨a₀, h0⟩
    rw [e, le_antisymm (l a₀ h0) (least h hh)]
  obtain ⟨sl, g⟩ := F.good
  obtain ⟨vals₀, no, numbered, stored⟩ := stored_state ok F.task F.caps.1 F.caps.2.1 0 g table49 fun _ => rfl
  let s := strOf Wit.cells G
  let t : Engine.Task (eng G) := ⟨.batch P ρ₀ no 4⟩
  have ht : t.Ok := ⟨nofun, sub, h2.trans_le two.ge, by norm_num⟩
  obtain ⟨a₁, out, mem, ho, en⟩ := Wit.calm_path (z := Wit.cells) (σ := pattern) ok ht h0 k.nb (Wit.cells_sign (by simp [kindOf, t]))
    ⟨fun _ _ _ => rfl, Wit.cells_source⟩
  let p₀ : Plan k := ⟨t, 0, 0, (1, 0), 0, sl⟩
  have old : p₀.all = P := union_empty _
  have hh : (p₀.t.old.sort (· ≤ ·)).head? = some a₀ := by
    show (({a₀, b₀} : Finset (Fin G.n)).sort (· ≤ ·)).head? = _
    rw [sort_insert (· ≤ ·) (fun _ e => mem_singleton.1 e ▸ lt.le) (by simpa using ne)]; rfl
  have some' (j) (hj : j ∈ p₀.all) : (if j ∈ t.old ∪ t.new then some (a₁ j) else none).isSome := by rw [if_pos hj]; rfl
  obtain ⟨r₀, a1, a2, a3, a4⟩ := first_stops (p := p₀) (n := 8) ⟨a₀, old ▸ h0⟩ some' rfl
    (layoutFits placing G.cls Wit.placed k.nb t ht) (Wit.programs (eng G) _ t _ ht (Wit.placed t ht)).1 mem
  obtain ⟨vals₁, loop⟩ := Later.play_loop (p := p₀) (K := 0) (dr := dr) (OK := table49) (s := s) (by decide : 2 < 15) hh some' 15 0 r₀ rfl a2 a3
    fun _ => a4
  let OG (x : Point (E G)) : Val (E G) := if x.2.2 = 0 then vals₀ x.2.1 else vals₁ (Wit.Carry.spot x.2.1)
  obtain ⟨cs₀, L₀, X₁, z₁, key, a, s₀, g₁, B₁, names, hno, -, wr, e1, e2, e3, e4, e5, -, e6, e7⟩ := stored OG fun _ _ => if_pos rfl
  let p := planOn k ρ₀ dr sl t a (1, 0) cap
  have Bp : Base p dr X₁ := base_on g B₁ ht rfl (hno ▸ wr.place.1) sub ⟨a₀, h0⟩ (disjoint_empty_left _) (disjoint_empty_left _) nofun
    (by rw [seats_len]; show _ + #(P ∪ ∅) ≤ _; rw [union_empty, two]; exact hn) fun j hj => names j (sub hj)
  have gates : X₁.b.gates.length = 1 := congrArg List.length B₁.gates.1
  obtain ⟨X₂, g₂, R₂⟩ := Later.play_starts (K := 0) (OK := table49) (OG := OG) (z := z₁) Bp a1
  obtain ⟨X₃, cs, giv, r₃, g₃, R₃, len, q⟩ := loop OG (fun i _ j e he x => by
    have : i = Wit.Carry.spot e ∧ e.pieces t = P := by
      unfold Enter.echoAt at he
      split_ifs at he with h1 h2 h3 h4 <;> cases he
      · exact ⟨h1, rfl⟩
      · exact nomatch h2.1
      · exact ⟨h3.2, rfl⟩
      · exact ⟨h4.2, rfl⟩
    rw [this.1]
    exact if_neg (by show ∑ _i ∈ e.pieces t, (1 : Piece) ≠ 0; rw [this.2]; exact two_pieces ne)) p.name p.o p.κ p.sl X₁ z₁ Bp [] _ X₂ rfl R₂
  obtain ⟨e, he, gate⟩ := Later.play_gate (OK := table49) (OG := OG) (s := s) (z := z₁) Bp rfl hh R₃ len
    (fun j hj => (q j hj).trans (congrArg _ (if_pos hj))) (ho a₀ h0)
  obtain ⟨V, E₁⟩ := en e he
  obtain ⟨mk, mw, n, N, tr, S⟩ := Wit.tried E₁
  obtain ⟨_, _, _, _, same⟩ := wr.same
  have home := wr.place.2
  rw [← home] at S
  have T₁ : Leads table49 (inside z₁) P a₀ key key1 := ⟨ok, apart, leads, least, home ▸ sub, home ▸ h2.trans_le two.ge, wr.whole.1⟩
  let own := batchOf 1 e
  let sb := (Gate.realBatch (inside z₁) P key ones own 0 0).2
  let f := firsts table49 (inside z₁) P key 0 own 0
  have len₁ : (inside z₁).runs.length = 1 := by rw [same]; exact e4
  obtain ⟨f₀, z', ent, w', bare⟩ : ∃ f₀ z', Walk table49 ((W G).K.enter ((side (G := G) k.pk).sid (k.A.of (k.A.sid p.rd))) e z₁)
      (some f₀, z') ∧ inside z' = shared sb 0 ∧ z'.2.2.2.bare = fun j => (f j).elim 0 fun x => vec (Whole.PadLayer.opening t x) := by
    have j₁ : Walk table49 (Join.enter ((side (G := G) k.pk).sid (k.A.of (k.A.sid p.rd))) e (inside z₁)) (some f, sb) := by
      subst hno
      rw [Join.enter, E₁.task.1, if_pos (by
        exact ⟨home, by rw [same]; exact e5.trans_lt hB, T₁.takes, two.trans_le ((ok.2 ρ₀).2.1.trans (ok.2 ρ₀).2.2.1), le_rfl, by omega⟩)]
      exact .ask ((Walk.unif (0, 0)).bind ((Walk.sample (Wit.zero_dithers G _)).bind (home ▸ .ret _)))
    have up (j) (x) (hx : f j = some x) : unpadded e (inside z₁) j x = x := by
      rw [unpadded, E₁.task.1]
      dsimp only [f, firsts] at hx ⊢
      split at hx <;> cases hx
      dsimp only [t]
      rw [hno]; rfl
    let y := State.finalOn ⟨(sb, z₁.2.2.2.w.2), z₁.2.2.2.pads, fun j => ((f j).map (unpadded e (inside z₁) j)).elim 0
      fun x => vec (Whole.PadLayer.opening e.t x)⟩ true e.t.old 0
    have w : Walk table49 (Whole.PadLayer.enter true ((side (G := G) k.pk).sid (k.A.of (k.A.sid p.rd))) e z₁.2.2.2) y :=
      j₁.bind ((Walk.unif 0).map _)
    refine ⟨_, (z₁.1, z₁.2.1, z₁.2.2.1, y.2), w.map _, rfl, funext fun j => ?_⟩
    show ((f j).map _).elim 0 _ = _
    rw [E₁.task.1]
    rcases hx : f j with _ | x
    · rfl
    · rw [Option.map_some, up j x hx]
  obtain ⟨π, X₄, c₄, h₄⟩ := gate f₀ z' ent
  let ps (a b : Party G) := (π a b).2
  let pool := poolOf table49 (inside z₁) P key (0, ps) own 0
  let z₄ := ((side k.pk).refinal p.t.old π z').2
  have last : sb.runs = (inside z₁).runs ++ [.batch P key] := rfl
  have e₄ : inside z₄ = shared (shared sb 0) ps := congrArg (shared · ps) w'
  have b₁ := shared_at last 0
  obtain ⟨M₁, m₁⟩ := b₁.1
  have b₂ := shared_at (u := shared sb 0) (by rw [m₁]; exact last) ps
  obtain ⟨M₂, m₂⟩ := b₂.1
  have e₅' : inside z₄ = { sb with place := M₂ } := by rw [e₄, m₂, m₁]
  obtain ⟨tk, sum⟩ := entry_sum_leads T₁
  let d := ∑ j, (f j).elim 0 (·.key)
  let dw (i : Tn) := ∑ j, ((f j).bind (·.attempts i)).elim 0 (·.1)
  have whole' : mk + d = Box.whole (G.cls key.home).row key1 tk := by
    rw [← sum 0 fun j => (own j).entry.k, ← N.1]
    exact congrArg _ (Wit.sum_first _ _ _)
  obtain ⟨L, X₅, z₅, l3, g₅, h₅, ⟨_, _, _, _, same₅⟩, hm⟩ := entry_passes (K := 0) (OK := table49) (OG := OG) (s := s) (z := z₄) (key := key)
    (kr := fun j => (own j).entry.key) (pool := pool) (d := d) (dw := dw) Bp 0 h₄
    (by rw [e₅', gates, ← len₁]; exact List.getElem?_concat_length) (fun j hj => by
      rw [e₄, gates, ← len₁, b₂.2 j _ _ (b₁.2 j _ _ (Wit.batch_member (Set.mem_singleton _) (T₁.all.symm ▸ old ▸ hj))), m₁]
      rfl) (entry_sigma N whole')
  let y := fun j => liveFrom V.sh (unlisted (e.shares j)) (0, 0)
  let tie := tiesOf V.sh (.gate (0, 0)) gateIx
  let rd (j : Party G) : Ready := ⟨y j, (thirdOf table49 key 0 j (0, 0) (y j)).y1⟩
  have hd : mk.v + d.v = Box.plain (G.cls key.home).row key1 := congrArg Auth.v whole'
  have u₅ : (inside z₅).runs[1]? = some (.batch P key) := by rw [same₅, e₅', ← len₁]; exact List.getElem?_concat_length
  have idle₅ : (inside z₅).requests = [] ∧ (inside z₅).met = 0 := by
    rw [same₅, e₅']; exact ⟨(congrArg State.requests same).trans e6, (congrArg State.met same).trans e7⟩
  obtain ⟨z₆, X₆, z₇, X₇, z₈, X₈, z₉, X₉, t₆, t₇, t₈, t₉, h₉, sg⟩ := wave_passes (K := 0) (OK := table49) (OG := OG) (s := s) (m := m) (t := rd)
    Bp h₅ rfl ne l3 (gates ▸ u₅) idle₅ hN T₁.lead
    (fun j hj => ⟨hm j hj, congrArg (Option.map _) (tr j)⟩) More.pick49 ((sum_pair (f := fun j =>
      (testLine (y j).test (G.cls key.home).row c49 d.v).sent (Least P j)) ne).symm.trans (S.three ⟨a₀, h0⟩ hd c49).1)
  let row := (G.cls key.home).row
  let gv : Fp := (logRatio row 0 key1 c49 : ℤ) + (Wit.coin True).gn + 0
  let second (j : Party G) (i : Fin 256) := (digitLine ((rd j).rows.digit i) (dw (0, 0)) i).sent (Least P j)
  let Wv := second a₀ + second b₀
  let fourth (j : Party G) := Wit.fourth row (gating row d.v (dw (0, 0)) Wv (rd j) c49) (inF3 gv)
  let fifth (j : Party G) := answered (rd j).y1 (pool j).ks c49 + coverOn (fun i => ((rd j).rows.cover i).unmasked) (fourth a₀ + fourth b₀)
  let v := fifth a₀ + fifth b₀
  have pk (W) : pickOn table49 row ones (table49.mu (key.pk ones) m) tie W = some c49 := More.pick49 ..
  have sm : Summed P row d.v (dw (0, 0)) rd (fun j => (pool j).ks) (pickOn table49 row ones (table49.mu (key.pk ones) m) tie) Wv (inF3 gv) v :=
    ⟨fun _ => by rw [sum_pair ne]; rfl, fun ch e => by cases (pk _).symm.trans e; exact (S.three ⟨a₀, h0⟩ hd c49).1.symm,
      fun ch e => by cases (pk _).symm.trans e; rw [sum_pair ne, sum_pair ne]⟩
  have few : #P ≤ 128 := two.trans_le (by omega)
  let part (j : Party G) : Common.Pair := 0 + (thirdOf table49 key 0 j (0, 0) (y j)).e
  obtain ⟨n1, n0, r0⟩ := Wit.lone_nonce S ne fun i => E₁.lone b₀ h1 ne.symm _ _
  have p1 : part b₀ = 0 := (zero_add _).trans ((congrArg (residue _ · 0) n1).trans r0)
  have p0 : part a₀ = -residue row (Box.nonce tie) 0 := (zero_add _).trans ((congrArg (residue _ · 0) n0).trans (Wit.residue_neg _ _))
  have ans := S.answers (O := table49) (A := ones) (key := key) (u := (Wit.coin True, 0)) (t := rd) (dth := 0) (part := part) ⟨a₀, h0⟩ few
    ⟨rfl, rfl⟩ hd wr.whole.1.2.2.2.1 (T₁.ks ps) (by
      rw [show dw (0, 0) = ∑ j, _ from rfl, ← sum_subset (subset_univ P) fun j _ hj => by
        rw [show f j = none from if_neg fun c => hj (mem_sdiff.1 c).1]; rfl]
      exact sum_congr rfl fun j hj => by rw [firsts_at (T₁.all.symm ▸ hj) (tr j)]; rfl) (fun j _ => ⟨rfl, rfl⟩) sm
  have z5 := Wit.fifth S ⟨a₀, h0⟩ few hd (fun _ => rfl) sm (pk _) (Wit.accepts_at49 _)
  have wt : wTilde row ones tie Wv = 0 := by
      rw [show wTilde _ ones _ _ = _ from ans.2.1, sum_pair ne, p0, p1, show Common.image ones 0 = 0 by
        simp [Common.image, Common.modq, Common.Mat.app, Common.ringMul, funext_iff], show ∀ v : Common.Pair, Common.image ones (-v) =
        -Common.image ones v by simp [Common.image, Common.modq, Common.Mat.app, Common.ringMul, funext_iff, add_comm, ← sum_neg_distrib],
        show enc' 14 0 = 0 from funext fun _ => by rw [enc']; simp only [Pi.zero_apply]; decide +kernel, add_zero, add_comm,
        Wit.enc_neg]
  have zs : (fun i => ((v i).val : Common.Fq)) + Common.modq (residue row (Box.nonce tie) 0).1 = Common.scale c49 (Common.modq key1.1) := by
      rw [z5, show ∑ j ∈ P, (pool j).ks = _ from T₁.ks ps, sum_pair ne,
        show (rd a₀).y1 = Common.modq (part a₀).1 from rfl, show (rd b₀).y1 = Common.modq (part b₀).1 from rfl, p0, p1]
      funext i
      simp [Common.modq]
  let mu := table49.mu (key.pk ones) m
  let pt (j : Fin 16) := points row ones mu 0 j
  let l : List Box.Ora := [.a key.rho, .h (key.pk ones).encode, .h (Common.take 64 (table49 (.h (key.pk ones).encode)) ++ m)] ++
    List.ofFn (fun j => .h (pt j)) ++ List.ofFn fun j => .h (Common.take 48 (table49 (.h (pt j))))
  rw [gates] at hm t₆
  rw [show p.o = #(G.on ρ₀) from seats_len] at c₄
  obtain ⟨x₀, hx₀⟩ : ∃ x, f a₀ = some x := ⟨_, if_pos (T₁.all.symm ▸ h0)⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x, f b₀ = some x := ⟨_, if_pos (T₁.all.symm ▸ h1)⟩
  have seats : p.seats = [a₀, b₀] := by
    show ({a₀, b₀} : Finset (Fin G.n)).sort (· ≤ ·) ++ ((∅ : Finset (Fin G.n)) \ P).sort (· ≤ ·) = _
    rw [sort_insert (· ≤ ·) (fun _ e => mem_singleton.1 e ▸ lt.le) (by simpa using ne), empty_sdiff, sort_empty, sort_singleton]
    rfl
  refine ⟨OG, z₁, X₁, key, X₉.b.runs, ⟨g₁, ⟨sl, cs₀, L₀, B₁⟩, s₀, wr, e1, e2, by simp [e3]⟩, no, ⟨hno, numbered⟩,
    _, _, _, _, _, d, dw, univ.filter fun i => (x₀.attempts i).isSome, mem_filter.2 ⟨mem_univ _, by
      have := firsts_at (O := table49) (s := inside z₁) (key := key) (π := 0) (dth := 0) (T₁.all.symm ▸ h0) (tr a₀)
      rw [show firsts _ _ _ _ _ _ _ _ = _ from hx₀, Option.bind_some] at this
      rw [this]; rfl⟩, g₂.trans g₃, c₄, ?_, _, _, tie, g₅, fun j hj => ?_, u₅, idle₅.1,
    fun j hj => ⟨_, congrArg PartyRun.stage (hm j (old ▸ hj)), _, congrArg (Option.map _) (tr j), rfl⟩,
    _, _, _, _, _, _, _, _, Wv, gv, _, v, t₆, t₇, t₈, t₉, h₉.out.2, h₉.clean Bp, sg, rfl, ⟨_, 1, by rw [h₉.runs, seats]; rfl⟩, l,
    fun O hO => ?_⟩
  rotate_left
  · obtain ⟨c, hc⟩ := Enter.place_of (old ▸ hj : j ∈ p.all)
    have e := (h₅.world c j hc).1
    rw [Whole.LatticeCommit.seenOf, List.getElem?_map] at e
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e
    have e' : y.dg = (t, cs) := congrArg (·.2.1) e
    refine ⟨_, y, hy, congrArg (·.1) e, by rw [e'], ?_⟩
    rw [e']
    exact List.ne_nil_of_length_pos (len.symm ▸ (by decide : 0 < 15))
  · have agree {y} (h : y ∈ l) : O y = table49 y := hO y h
    have hA : O (.a key.rho) = ones := agree (by simp [l])
    have hmu : Table.mu O (key.pk ones) m = mu := by
      rw [Table.mu, agree (y := .h (key.pk ones).encode) (by simp [l]),
        agree (y := .h (Common.take 64 (table49 (.h (key.pk ones).encode)) ++ m)) (by simp [l])]
      rfl
    obtain ⟨a, b, c, d⟩ := Wit.signed49 (G := G) (O := O) hA (fun j => by
      rw [hmu, agree (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))),
        agree (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))]
      exact More.table_ball49 _) (wr.whole.1.2.2.2.1.symm.trans Wit.image_one) wt zs
    exact ⟨a, _, b, by rw [hA]; exact fixed_digest .., by rw [hA, wt, fixed_steer, c], d ▸ More.card49⟩
  have off {M : Type} [AddCommMonoid M] (g : Option First → M) (z : g none = 0) : ∑ j, g (f j) = g (some x₀) + g (some x₁) := by
    rw [← sum_subset (subset_univ P) fun j _ hj => by rw [show f j = none from if_neg fun c => hj (mem_sdiff.1 c).1, z], sum_pair ne, hx₀, hx₁]
  have both (j) (hj : j ∈ P) : j ∈ p.t.old \ G.C := T₁.all.symm ▸ hj
  simp only [side, State.finalOn, Option.getD_some, if_pos (both a₀ h0), if_pos (both b₀ h1), bare, hx₀, hx₁, Option.elim_some]
  refine (cancel Bp h₄ rfl ne _ _ _).trans ((opening_sum x₀ x₁ fun i => ?_).trans ?_)
  · cases (if_pos (T₁.all.symm ▸ h0)).symm.trans hx₀
    cases (if_pos (T₁.all.symm ▸ h1)).symm.trans hx₁
    simp only [own, batchOf, batchFrom, Option.isSome_map]
    split <;> simp only [Option.isSome_map]
  · rw [show d = _ from off (·.elim 0 (·.key)) rfl, show dw = _ from funext fun i => off (fun x => (x.bind (·.attempts i)).elim 0 (·.1)) rfl]
    rfl
end Moulin.Proof.Late.Wit.Few.Even
