import MoulinUnaided.Proof.EngineWitness.PathEnter
import MoulinUnaided.Proof.Whole.Channels.LateWitSignRound
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredNet
open MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open MoulinUnaided.Whole.Pairwise.Path (walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {p : Plan k} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {X₀ X : Board k}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {z z' : (W G).K.σ}
  {c : ℕ} {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {giv : MoulinUnaided.Box.Party G → Engine.Dealt} {L : List (Item G)}

variable (K dr OK OG s) in
def Calls (x : Turn (E G) (Item G) Empty) (y : (stack k idle).Out) (z : (W G).K.σ) (X : Board k) (z' : (W G).K.σ) (X' : Board k) :
    Prop := ∃ e b t, Walk (top OK OG k) ((linked k idle).host (.go x e) (pack K dr s z X)) (some ((some y, b), t), pack K dr s z' X')
def Plan.aft (p : Plan k) (cs : List (Common (E G))) (L : List (Item G)) : Hold (E G) (Item G) := ⟨true, (p.t, cs), p.rd, past L⟩
variable (p X₀ cs L X) in
structure Past : Prop where
  batch : p.t.kind matches .batch ..
  len : cs.length = p.len
  world : ∀ c j, p.seats[c]? = some j → (seenOf X.w)[p.o + c]? = some (j, (p.t, cs), none) ∧ X.b.rid (p.o + c) = some p.rd ∧
    X.u.rid (p.o + c) = some p.rd ∧ p.o + c ∈ X.b.met
  runs : X.b.runs = X₀.b.runs ++ p.seats.map p.beg
  same : X.b.gates = X₀.b.gates ++ [⟨true, (p.t, cs), p.rd, []⟩] ∧ X.b.names = X₀.b.names ∧ X.b.listed = []
  low : ∀ c < p.o, X.b.rid c = X₀.b.rid c
  held : ∀ a ∈ X.b.held, a ∈ X₀.b.held ∨ (∃ ds, ds <:+ cs ∧ a = ⟨true, (p.t, ds), p.rd, []⟩) ∨ ∃ L', L' <:+ L ∧ a = p.aft cs L'
  out : X.u.out = [] ∧ X.v.lost = false
  keys : ∀ j ∈ p.all, MoulinUnaided.Whole.Pairwise.Holds X.u X.v p.rd j (· ∈ p.all.erase j) (p.κ j)
theorem all_old (b : p.t.kind matches .batch ..) : p.all = p.t.old := by
  obtain ⟨⟨_ | _ | _⟩, _⟩ := p <;> first | exact union_empty _ | cases b
theorem Past.more {M} (h : Past p X₀ X cs L) (e : L <:+ M) : Past p X₀ X cs M :=
  { h with held := fun a ha => (h.held a ha).imp_right (·.imp_right fun ⟨L', s, q⟩ => ⟨L', s.trans e, q⟩) }
theorem Past.clean (B : Base p dr X₀) (h : Past p X₀ X cs L) : ¬ X.b.Lost k.A (stack k idle) := by
  rintro (l | ⟨y, -, l⟩ | ⟨a, ha, a', ha', e, l⟩ | l)
  · exact l (h.runs ▸ nodup B)
  · exact absurd (h.same.2.2 ▸ l : _ ∈ []) List.not_mem_nil
  · have new {a} (q : (∃ ds, ds <:+ cs ∧ a = ⟨true, (p.t, ds), p.rd, []⟩) ∨ ∃ L', L' <:+ L ∧ a = p.aft cs L') : a.rid = p.rd := by
      obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := q <;> rfl
    obtain h1 | h1 := h.held a ha <;> obtain h2 | h2 := h.held a' ha'
    · exact B.clean.1 (.inr (.inr (.inl ⟨a, h1, a', h2, e, l⟩)))
    · exact B.fresh.1 a h1 ((congrArg Prod.fst e).trans (new h2))
    · exact B.fresh.1 a' h2 ((congrArg Prod.fst e).symm.trans (new h1))
    have n := (parts_len a).symm.trans ((congrArg (·.2.length) e).trans (parts_len a'))
    obtain rfl : a = a' := by
      rcases h1 with ⟨ds, s, rfl⟩ | ⟨M, s, rfl⟩ <;> rcases h2 with ⟨es, s', rfl⟩ | ⟨M', s', rfl⟩ <;>
        simp only [Plan.aft, past, List.length_append, List.length_map, List.length_nil, List.length_singleton] at n
      · rw [suffix_same s s' (by omega)]
      · have := s.length_le; omega
      · have := s'.length_le; omega
      · rw [suffix_same s s' (by omega)]
    exact l ⟨by split <;> rfl, rfl⟩
  · exact B.clean.1 (.inr (.inr (.inr (h.same.2.1 ▸ l))))
theorem play_gate {a : MoulinUnaided.Box.Party G → Engine.Kept (E G)} {out} (B : Base p dr X₀) (bt : p.t.kind matches .batch ..)
    (hh : (p.t.old.sort (· ≤ ·)).head? = some h) (R : Rest p K X₀ cs giv r X) (len : cs.length = p.len)
    (hr : ∀ j ∈ p.all, r j = .inl (some (a j))) (hout : (a h).out = some out) :
    ∃ e, MoulinUnaided.Engine.Witness.Holds (scene (ρ k) s p.t) a out e ∧ ∀ f z',
      Walk OK ((W G).K.enter ((side (G := G) k.pk).sid (k.A.of (k.A.sid p.rd))) e z) (some f, z') → ∃ π X',
        Calls K dr OK OG s (.gate p.o) (.inr (.inl ((side k.pk).refinal p.t.old π z').1)) z X ((side k.pk).refinal p.t.old π z').2 X' ∧
        Past p X₀ X' cs [] := by
  have old := all_old bt
  have ho : h ∈ p.t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have h0 := head_seat hh
  have long := B.long
  have ne : cs ≠ [] := fun e => by rw [e] at len; simp at len; omega
  have snd (i) (hi : i ∈ p.all) : p.sends i cs (r i) = some .final := by
    rw [Plan.sends, echoed, if_pos (by exact len)]; exact if_pos (decide_eq_true hi)
  have hd : (honest p.t.old).head? = some h := by
    rw [honest]; exact (Enter.honest_old B.honest).symm ▸ hh
  have seen (c j) (hc : p.seats[c]? = some j) : (seenOf X.w)[p.o + c]? = some (j, (p.t, cs), none) := by
    obtain ⟨b, hb, e1, e2, -⟩ := (R.seat c j hc).1.run
    rw [seen_of hb, e1, e2, hr j (seat_all hc)]; rfl
  have low (c b) (l : c < p.o) (hb : X.w.runs[c]? = some b) : b.dg.1 ≠ p.t :=
    B.other b (List.mem_of_getElem? ((R.glob.low c l).1.symm.trans hb))
  have kept (j) (hj : j ∈ p.t.old) : (X.w.run (p.t, cs) j).bind (·.kept) = some (a j) := by
    obtain ⟨c, hc⟩ := Enter.place_of (old ▸ hj : j ∈ p.all)
    obtain ⟨b, hb, e1, e2, -⟩ := (R.seat c j hc).1.run
    obtain ⟨b', hb'⟩ : ∃ b', X.w.run (p.t, cs) j = some b' := Option.isSome_iff_exists.1 (List.find?_isSome.2
      ⟨_, List.mem_of_getElem? hb, decide_eq_true ⟨(Enter.At.landed_eq _ _).1.trans e1, (Enter.At.landed_eq _ _).2.trans e2⟩⟩)
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb')
    have q := List.find?_some hb'
    obtain ⟨q1, q2⟩ := of_decide_eq_true q
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun l => low c' b' l hc' (congrArg Prod.fst q2))
    have l : i < p.seats.length := by have := (List.getElem?_eq_some_iff.1 hc').1; have := R.glob.len; omega
    obtain ⟨b₂, hb₂, f1, -⟩ := (R.seat i _ (List.getElem?_eq_getElem l)).1.run
    obtain rfl := Option.some.inj (hc'.symm.trans hb₂)
    rw [hb', show p.seats[i] = j from f1.symm.trans ((Enter.At.landed_eq _ _).1.symm.trans q1), hr j (old ▸ hj)]
    rfl
  obtain ⟨b, hb, e1, e2, -⟩ := (R.seat 0 h h0).1.run
  rw [hr h (old ▸ ho)] at hb
  let kp (j : MoulinUnaided.Box.Party G) := (X.w.run (p.t, cs) j).bind (·.kept)
  refine ⟨⟨p.t, out.told, fun j => out.held.map ((scene (ρ k) s p.t).share j ((kp j).elim 0 (·.σ))), X.w.holds (p.t, cs),
    fun j => (kp j).elim 0 (·.lo.2.2)⟩, ⟨rfl, rfl, fun j hj => by simp only [kp, kept j hj]; exact ⟨rfl, rfl⟩, fun j hj => ?_⟩,
    fun f z' en => ?_⟩
  · obtain ⟨⟨_ | _ | _⟩, _⟩ := p <;> first | exact absurd hj (notMem_empty _) | cases bt
  have mv := gates_at (K := (W G).on (pure 0)) (O := OK) (ρ := ρ k) (s := s) hb (by simpa [Run.Leads, landed, e1, e2] using hd) rfl
    (fun e => (B.passed _ (R.glob.passed ▸ e)).false) (fun j hj => by
      have hj : j ∈ p.all := by simpa [landed, e2, Echo.senders] using (mem_sdiff.1 hj).1
      obtain ⟨τ, q, -⟩ := (R.all j hj).tag _ (snd j hj)
      simp [landed, e2, q]) (by simp only [World.entry, landed, e2, Option.bind_eq_bind, Option.bind_some, hout]; rfl) en
  have P := (R.seat 0 h h0).1
  have r1 : X.b.rid (p.o + 0) = some p.rd := P.rid.1.trans (if_neg ne)
  let v := sees (W G) view (st s K X.c X.w z)
  have v0 : X.b.sees v (p.o + 0) = some (p.beg h, (p.t, cs), none) := R.glob.sees B h0 (seen 0 h h0)
  have dec (i : Decidable (h ∈ p.t.old ∧ cs.length = p.len ∧ p.o + 0 ∈ X.b.met)) : @decide _ i = true :=
    decide_eq_true ⟨ho, len, P.met (by omega)⟩
  have aim : X.b.aim k.A (stack k idle) v (.gate (p.o + 0)) = some ⟨p.o + 0, h, p.t, .test (.inl .final) (p.chn cs) fun _ => []⟩ := by
    simp only [Book.aim, v0, Option.filter, Plan.beg, r1]
    erw [if_pos (dec _)]
    rfl
  have D := below_at (A := k.A) (nb := k.nb) (b := X.b) (x := .gate (p.o + 0)) (done := .gated X.b.gates.length)
    (y := .gate (p.o + 0) (k.A.of (k.A.sid p.rd))) (b' := { X.b with gates := X.b.gates ++ [⟨true, (p.t, cs), p.rd, []⟩] }) views 0 aim (by
      have : v.runs.findIdx? (fun y => (honest p.t.old).head? = some y.1 ∧ y.2.1 = (p.t, cs)) = some (p.o + 0) := by
        obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 (show v.runs[p.o + 0]? = _ from seen 0 h h0)
        refine List.findIdx?_eq_some_iff_getElem.2 ⟨l, by rw [e]; exact decide_eq_true ⟨hd, rfl⟩, fun i li q => ?_⟩
        have m : i < X.w.runs.length := by have := R.glob.len; omega
        refine low i _ li (List.getElem?_eq_getElem m) ?_
        simpa [v, sees] using congrArg Prod.fst (of_decide_eq_true q).2
      rw [Book.deed]
      erw [aim, Option.bind_some, v0, Option.bind_some, r1, filter_self fun _ e => by
        cases e; exact decide_eq_true (R.glob.same.1 ▸ B.fresh.2.1), Option.bind_some, this]
      rfl)
    ((does (acts_move (name := sidOf) (OG := OG) (K := K) (u := X.c) (x := .pass (p.o + 0) _) nofun nofun nofun mv)).cmap _) (by
      erw [Book.note]
      simp only [Option.map_some, Option.bind_some]
      erw [v0, r1]
      rfl)
  have keys (a) (ha : a ∈ p.all) := (Enter.place_of ha).elim fun c' hc => R.glob.keys c' a hc (R.rids ne c' a hc)
  obtain ⟨r₁, sh, u', z₁, v', q, q1, q2, q3, q4, q5, π, q6⟩ := Path.goes_at (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (u := X.u) (v := X.v) D (B.lt h0) (by simp [R.glob.out.1]) B.honest (P.rid.2.trans (if_neg ne))
    B.sym keys (mem_union_left _ ho) (.inr ⟨_, _, _, rfl, fun i hi => have hi := (mem_erase.1 hi).2
      Exists.intro _ ⟨(R.all i hi).book _ (snd i hi), rfl, rfl, hld_chain R.glob.handled hi, by rw [hr i hi]; rfl⟩⟩) nofun
  cases q6
  refine ⟨_, ⟨u', _, X.c, _, v'⟩, ⟨_, _, _, walk_keyed q⟩, bt, len, fun c j hc => ⟨seen c j hc, (R.seat c j hc).1.rid.1.trans (if_neg ne),
    q3 ▸ (R.seat c j hc).1.rid.2.trans (if_neg ne), (R.seat c j hc).1.met (by omega)⟩, R.glob.runs,
    ⟨congrArg (· ++ _) R.glob.same.1, R.glob.same.2⟩, fun c l => (R.glob.low c l).2, fun a ha => (R.glob.held a ha).imp_right
      fun ⟨j, hj, ds, s, e⟩ => .inl ⟨ds, s, by rw [e, Plan.hld, decide_eq_true (old ▸ hj)]⟩, ⟨q4.trans R.glob.out.1, q2.trans R.glob.out.2⟩,
    fun j hj i hi => ?_⟩
  have := keys j hj i hi
  simp only [Notes.key, Vault.key, q5, q1] at this ⊢
  exact this
theorem Past.through (B : Base p dr X₀) (h : Past p X₀ X cs L) (hc : p.seats[c]? = some j) {v : View (E G) (Item G)}
    (hv : v.runs = seenOf X.w) :
    X.b.through v X₀.b.gates.length j = some (p.o + c, p.beg j, (p.t, cs), ⟨true, (p.t, cs), p.rd, []⟩) := by
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have run (c' : ℕ) : X.b.runs[p.o + c']? = (p.seats[c']?).map p.beg := by
    rw [h.runs, List.getElem?_append_right (by rw [B.len.2.1]; omega), B.len.2.1, Nat.add_sub_cancel_left, List.getElem?_map]
  have f : (List.range X.b.runs.length).find? (fun c => X.b.rid c = some p.rd ∧ ∃ y ∈ X.b.runs[c]?, y.seat = j) = some (p.o + c) := by
    refine List.find?_range_eq_some.2 ⟨decide_eq_true ⟨(h.world c j hc).2.1, _, by rw [run, hc]; rfl, rfl⟩,
      List.mem_range.2 (by rw [h.runs, List.length_append, List.length_map, B.len.2.1]; omega), fun c' l => ?_⟩
    rw [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rintro ⟨e', y, hy, e⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun l => B.fresh.2.2.1 c' ((h.low c' l).symm.trans e'))
    rw [Option.mem_def, run] at hy
    obtain ⟨i', hi, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact Enter.seat_ne hc hi (by omega) e
  have s : X.b.sees v (p.o + c) = some (p.beg j, (p.t, cs), none) := by
    simp [Book.sees, run, hc, hv, (h.world c j hc).1, Plan.beg, Option.filter]
  simp only [Book.through, h.same.1, List.getElem?_concat_length, Option.bind_some]
  erw [f]
  simp [s, Option.filter, (h.world c j hc).2.2.2]
theorem Past.keep {v' : Vault (E G) (T G)} (h : Past p X₀ X cs L) (q : v'.keys = X.v.keys) (i) (hi : i ∈ p.all) :
    MoulinUnaided.Whole.Pairwise.Holds (T := T G) X.u v' p.rd i (fun a : MoulinUnaided.Box.Party G => a ∈ p.all.erase i) (p.κ i) :=
  fun a ha => ⟨q ▸ (h.keys i hi a ha).1, by rw [Vault.key, q]; exact (h.keys i hi a ha).2⟩
theorem net_passes {x a sh} (B : Base p dr X₀) (h : Past p X₀ X cs (x :: L)) (hj : j ∈ p.all) (hw : request x = none)
    (hz : ((inside z).place X₀.b.gates.length j).seen = L) (hz' : ((inside z').place X₀.b.gates.length j).seen = x :: L)
    (hr : Walk OK ((W G).K.answer (call (.net X₀.b.gates.length j x)) z) (a, z'))
    (hs : MoulinUnaided.Whole.BaseLayer.shown (.net X₀.b.gates.length j x) a = some sh)
    (sent : ∀ e ∈ MoulinUnaided.Whole.DigestLayer.later p.t j L.length, ∀ i ∈ p.all.erase j, ⟨i, .inr e, p.aft cs L, MoulinUnaided.Whole.BaseLayer.listed x i⟩ ∈ X.b.sent) :
    ∃ X', Step (top OK OG k) (pack K dr s z X) (pack K dr s z' X') ∧ Past p X₀ X' cs (x :: L) ∧ X.b.sent ⊆ X'.b.sent ∧
      ∀ e ∈ MoulinUnaided.Whole.DigestLayer.later p.t j (L.length + 1), ⟨j, .inr e, p.aft cs (x :: L), MoulinUnaided.Whole.BaseLayer.said sh⟩ ∈ X'.b.sent := by
  obtain ⟨c, hc⟩ := Enter.place_of hj
  have old := all_old h.batch
  set g := X₀.b.gates.length
  let v := sees (W G) view (st s K X.c X.w z)
  let v' := sees (W G) view (st s K X.c X.w z')
  have th : X.b.through v g j = _ := h.through B hc rfl
  have hold' (M) : X.b.holds (p.o + c, p.beg j, (p.t, cs), ⟨true, (p.t, cs), p.rd, []⟩) M = p.aft cs M := if_pos (old ▸ hj)
  have iv : v.items g j = L := hz
  have iv' : v'.items g j = x :: L := hz'
  obtain ⟨st₁, ha, hst⟩ : ∃ st₁, X.b.aim k.A (stack k idle) v (.net g j x) = some ⟨p.o + c, j, p.t, st₁⟩ ∧ (st₁ = .other ∨
      ∃ e ∈ MoulinUnaided.Whole.DigestLayer.later p.t j L.length, st₁ = .test (.inr e) ((p.aft cs L).chain k.A (stack k idle)) (MoulinUnaided.Whole.BaseLayer.listed x)) := by
    refine ⟨_, by simp only [Book.aim, th, Option.map_some, iv, hold']; rfl, ?_⟩
    rcases e : Option.filter _ _ with _ | e'
    exacts [.inl rfl, .inr ⟨e', (Option.filter_eq_some_iff.1 e).1, rfl⟩]
  obtain ⟨done, b', hn, q⟩ : ∃ done b', X.b.note k.A (stack k idle) v v' (some (.inr (.inr sh))) 0 (.net g j x) = (done, b') ∧
      ((MoulinUnaided.Whole.DigestLayer.later p.t j (L.length + 1) = none ∧ done = .nothing ∧ b' = X.b) ∨ ∃ e ∈ MoulinUnaided.Whole.DigestLayer.later p.t j (L.length + 1), (done, b') =
        X.b.echo k.A (stack k idle) j (.inr e) (p.aft cs (x :: L)) (MoulinUnaided.Whole.BaseLayer.said sh) g (x :: L)) := by
    refine ⟨_, _, rfl, ?_⟩
    have w : ((stack k idle).wave x).isSome = false := congrArg Option.isSome hw
    simp only [Book.note, th, Option.bind_some, iv', hold', w, Bool.false_eq_true, if_false, List.length_cons]
    rcases e : MoulinUnaided.Whole.DigestLayer.later p.t j (L.length + 1) with _ | e'
    · exact .inl ⟨rfl, by erw [e]; rfl, by erw [e]; rfl⟩
    · exact .inr ⟨e', rfl, by erw [e]; rfl⟩
  have act := does_later (W := W G) (ρ := ρ k) (OG := OG) (s := s) (K := K) (u := X.c) (w := X.w) (S := side k.pk) (y := .net g j x) ⟨_, rfl⟩ hr
  rw [show (side k.pk).shown (.net g j x) _ = some sh from hs] at act
  have D := below_at (A := k.A) (nb := k.nb) (ρ := ρ k) (OK := OK) (OG := OG) (y := .net g j x) views 0 ha
    (by simp only [Book.deed]; erw [th]; rfl) act hn
  have dn : done = .nothing ∨ ∃ n d l, done = .echo n d l := q.imp (·.2.1) fun ⟨_, _, e⟩ => ⟨_, _, _, congrArg Prod.fst e⟩
  obtain ⟨r₁, y, u', z₁, v₁, w, q1, q2, -, -, -, q3⟩ := Path.goes_at (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (u := X.u) (v := X.v) D (B.lt hc) (by simp [h.out.1]) B.honest (h.world c j hc).2.2.1 B.sym h.keys hj
    (hst.imp_right fun ⟨e, he, e'⟩ => ⟨_, _, _, e', fun i hi => ⟨_, sent e he i (mem_erase.2 ⟨(mem_erase.1 hi).1, by
      have := (mem_erase.1 hi).2
      cases e <;> first | exact mem_union_left _ this | exact mem_union_right _ this⟩), rfl, rfl, rfl, rfl⟩⟩)
    (by rcases dn with rfl | ⟨_, _, _, rfl⟩ <;> nofun)
  obtain ⟨e3, rfl⟩ := q3.plain dn
  cases e3
  refine ⟨⟨X.u, b', X.c, X.w, v₁⟩, ⟨_, _, walk_keyed w⟩, ?_⟩
  rcases q with ⟨e, -, rfl⟩ | ⟨e, he, q⟩
  · exact ⟨{ h with out := ⟨h.out.1, q2.trans h.out.2⟩, keys := h.keep q1 }, fun _ => id, by simp [e]⟩
  obtain rfl : b' = _ := congrArg Prod.snd q
  have ns : (.inr e : Title) ≠ .inr .stored := fun c => by
    cases c
    have bt := h.batch
    rw [Option.mem_def] at he
    unfold MoulinUnaided.Whole.DigestLayer.later at he
    rw [if_neg (not_not.2 (old ▸ hj))] at he
    split at he <;> simp_all
  refine ⟨{ h with
      out := ⟨h.out.1, q2.trans h.out.2⟩, keys := h.keep q1, same := ⟨h.same.1, (if_neg ns).trans h.same.2.1, h.same.2.2⟩
      held := fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr (.inr ⟨_, List.suffix_rfl, e⟩)) (h.held a) },
    fun _ => List.mem_cons_of_mem _, fun e' he' => ?_⟩
  cases Option.some.inj (he.symm.trans he')
  exact List.mem_cons_self ..
variable (p cs) in
def streams (n : Fin 4) (M : List (Item G)) (a b : MoulinUnaided.Box.Party G) : MoulinUnaided.Whole.PadLayer.Long :=
  k.A.through k.f (p.κ a b) (.request n ((p.aft cs M).chain k.A (stack k idle)))
theorem pad_passes {x y a q M} {n : Fin 4} (B : Base p dr X₀) (h : Past p X₀ X cs L) (hj : j ∈ p.all)
    (hx : (∃ i, x = .net X₀.b.gates.length j i ∧ y = .net X₀.b.gates.length j i ∧ (request i).isSome ∧
        MoulinUnaided.Whole.DigestLayer.later p.t j ((inside z).place X₀.b.gates.length j).seen.length = none ∧
        (view z').2.getLast? = some (j, X₀.b.gates.length, M)) ∨ ∃ c i M₀, x = .turn c i ∧ y = .turn c i ∧
        (view z).2[c]? = some (j, X₀.b.gates.length, M₀) ∧ (view z').2[c]? = some (j, X₀.b.gates.length, M))
    (hr : Walk OK ((W G).K.answer (call y) z) (a, z')) (hs : MoulinUnaided.Whole.BaseLayer.shown y a = some ((.quiet, some q), []))
    (hn : tally (stack k idle) M = n) (hS : MoulinUnaided.Whole.BaseLayer.parties z' X₀.b.gates.length = p.t.old) :
    ∃ z'' X', Calls K dr OK OG s x (.inr (.inr ((.quiet, some (z'.2.2.2.bare j + pad (streams p cs n M) p.t.old j)), []))) z X z'' X' ∧
      Past p X₀ X' cs L ∧ z''.2.2.2.w = z'.2.2.2.w := by
  obtain ⟨c, hc⟩ := Enter.place_of hj
  have old := all_old h.batch
  set g := X₀.b.gates.length
  let v := sees (W G) view (st s K X.c X.w z)
  let v' := sees (W G) view (st s K X.c X.w z')
  have th : X.b.through v g j = _ := h.through B hc rfl
  have pd : X.b.pad k.A (stack k idle) (some (j, g, M)) =
      (.wave n ((p.aft cs M).chain k.A (stack k idle)), { X.b with step := some (j, g, M) }) := by
    simp only [Book.pad, Option.bind_some, h.same.1, g, List.getElem?_concat_length]
    have l : tally (stack k idle) M < 4 := hn.trans_lt n.2
    rw [dif_pos ⟨by have := h.batch; revert this; cases p.t.kind <;> exact id, l⟩]
    obtain rfl : n = ⟨_, l⟩ := Fin.ext hn.symm
    simp only [Option.getD_some, ← h.same.1]
    rfl
  have act := does_later (W := W G) (ρ := ρ k) (OG := OG) (s := s) (K := K) (u := X.c) (w := X.w) (S := side k.pk) (y := y)
    (by cases y <;> exact ⟨_, rfl⟩) hr
  rw [show (side k.pk).shown y a = some _ from hs] at act
  have D : Path.Below (Λ := digests k idle) (mid (W := W G) OK OG) (net k idle) x ⟨p.o + c, j, p.t, .other⟩ ()
      (X.b, st s K X.c X.w z) (some (.inr (.inr ((.quiet, some q), []))), { X.b with step := some (j, g, M) })
      (.wave n ((p.aft cs M).chain k.A (stack k idle))) () ({ X.b with step := some (j, g, M) }, st s K X.c X.w z') := by
    rcases hx with ⟨i, rfl, rfl, w, lt, e⟩ | ⟨c', i, M₀, rfl, rfl, e₀, e⟩
    · refine below_at (A := k.A) (nb := k.nb) (ρ := ρ k) (y := .net g j i) views 0 ?_ (by simp only [Book.deed]; erw [th]; rfl) act ?_
      · simp only [Book.aim]
        erw [th, Option.map_some, show MoulinUnaided.Whole.DigestLayer.later _ _ _ = none from lt]
        rfl
      · simp only [Book.note, Option.bind_some]
        erw [th, Option.bind_some, if_pos w, if_pos rfl, e, pd]
        rfl
    · have aim : X.b.aim k.A (stack k idle) v (.turn c' i) = some ⟨p.o + c, j, p.t, .other⟩ := by
        simp only [Book.aim]
        erw [e₀, Option.bind_some, th]
        rfl
      refine below_at (A := k.A) (nb := k.nb) (ρ := ρ k) (y := .turn c' i) views 0 aim (by simp only [Book.deed]; erw [aim]; rfl) act ?_
      simp only [Book.note]
      erw [if_pos rfl, e, pd]
  obtain ⟨r₁, y, u', z₁, v₁, w, q1, q2, -, -, -, rfl, π, q3, val⟩ := Path.goes_at (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (u := X.u) (v := X.v) D (B.lt hc) (by simp [h.out.1]) B.honest (h.world c j hc).2.2.1 B.sym h.keys hj
    (.inl rfl) nofun
  cases q3
  have e (π₀) : pad (merge p.t π π₀) (MoulinUnaided.Whole.BaseLayer.parties z' g) j = pad (streams p cs n M) p.t.old j := by
    rw [hS]
    refine sum_congr rfl fun i hi => ?_
    have hj' : j ∈ p.t.old \ G.C := mem_sdiff.2 ⟨old ▸ hj, B.free hj⟩
    split_ifs with l l'
    · exact (if_pos ⟨l, hj', hi⟩).trans (val j (old ▸ hj) i (mem_sdiff.1 hi).1 l)
    · exact congrArg Neg.neg ((if_pos ⟨l', hi, hj'⟩).trans (val i (mem_sdiff.1 hi).1 j (old ▸ hj) l'))
    · rfl
  let π' := merge p.t π (((side k.pk).pads z' g M).getD (Classical.arbitrary _))
  refine ⟨((side k.pk).repad g M j π' z').2, ⟨X.u, { X.b with step := some (j, g, M) }, X.c, X.w, v₁⟩,
    ⟨_, { X.b with step := some (j, g, M) }, y, by rw [← e]; exact walk_keyed w⟩,
    { h with out := ⟨h.out.1, q2.trans h.out.2⟩, keys := h.keep q1 }, rfl⟩
end Moulin.Proof.Late.Wit.Later
