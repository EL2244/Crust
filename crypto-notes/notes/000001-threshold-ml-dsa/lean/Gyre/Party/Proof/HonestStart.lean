import Gyre.Party.Proof.HonestStartTest
import Gyre.Party.Proof.AlgebraProgram
/-! # An honest batch: the list, the dealings and the test -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

/-- The polynomial of the extracted value number `t`. -/
def Cast.tapePoly (O : Oracles) (K : Cast) (t : ℕ) : Fq[X] := (K.L.map fun i : ℕ => C ((i : Fq) ^ (t % (K.L.length - K.B.f))) *
  interp (K.B.seeded i) ((K.B.seeded i).map fun l => K.B.stream O (K.key O i l) i l) (t / (K.L.length - K.B.f))).sum
theorem tapePoly_low (hK : K.Fine O) (t : ℕ) : (K.tapePoly O t).natDegree ≤ K.B.f := by
  rw [Cast.tapePoly, ← List.sum_toFinset _ hK.nodup]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le ..).trans ?_
  have hi := List.mem_toFinset.1 hi
  have := Lagrange.degree_interpolate_lt (s := (K.B.seeded i).toFinset) (v := (Nat.cast : ℕ → Fq))
    (fun a => (entry (K.B.seeded i) ((K.B.seeded i).map fun l => K.B.stream O (K.key O i l) i l) a).getD (t / (K.L.length - K.B.f)) 0)
    (hK.nodes i).injOn
  rw [List.toFinset_card_of_nodup (hK.nodes i).1, hK.seeded hi] at this
  exact natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast this))
theorem tape_point (hK : K.Fine O) (i t : ℕ) : tape K.L (K.L.map (K.point O · i)) K.B.f t = (K.tapePoly O t).eval (i : Fq) := by
  rw [tape, Cast.tapePoly, ← List.map_prod_left_eq_zip, List.map_map, eval_listSum, List.map_map]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp, eval_mul, eval_C]
  exact congrArg _ (through_eval (hK.nodes j).1 _ (fun a _ => stream_length j a) i _)
theorem tapePoly_clear (hK : K.Fine O) (t : ℕ) : (K.tapePoly O t).eval 0 = clear O K.x K.link K.fresh K.B t := by
  have := tape_point hK 0 t
  rw [Nat.cast_zero] at this
  exact this.symm
theorem getD_upTo {α : Type} (g : ℕ → α) (d : α) {N i : ℕ} (hi : i ∈ upTo N) : ((upTo N).map g).getD (i - 1) d = g i := by
  obtain ⟨h1, h2⟩ := mem_upTo.1 hi
  rw [List.getD_eq_getElem _ _ (by simp [upTo]; omega)]
  simp [upTo, show 1 + (i - 1) = i by omega]
/-- A hello that holds. -/
def Hails (O : Oracles) (x : Task) (i : ℕ) (h : Bytes) : Prop := h.length = helloHead + sigBytes ∧ O.validKey (cut h 64 kemBytes) ∧
  x.who.signed O i "gyre/hello" (helloText O (x.name O) i (h.take helloHead)) (h.drop helloHead)
theorem batchOf_ok {x : Task} {L : List ℕ} (rise : L.Pairwise (· < ·)) (mem : ∀ i ∈ L, 0 < i ∧ i < 256 ∧ i ∈ x.who.all)
    (count : x.who.T ≤ L.length ∧ L.length ≤ x.who.T + x.who.f ∧ L.length < 256) (h : ℕ → Bytes) (hh : ∀ i ∈ L, Hails O x i (h i)) :
    ∃ B, batchOf O x (putParties L ++ L.flatMap h) = some B ∧ B.listed = L ∧ B.objections = [] ∧ B.f = x.who.f ∧
      B.len = x.rows L.length + 16 ∧ ∃ b, B.sid = O.digest 13 b := by
  have p : parties (putParties L ++ L.flatMap h) 0 x.who.all = some L := parties_putParties [] _ count.2.2 rise mem
  have len : (putParties L ++ L.flatMap h).length = 1 + L.length * (1 + (helloHead + sigBytes)) := by
    rw [List.length_append, length_putParties, length_flat fun i hi => (hh i hi).1]; ring
  have o : objections O x.who L (putParties L ++ L.flatMap h) (1 + L.length * (1 + (helloHead + sigBytes))) = some [] := by
    simp [objections, len]
  have c : ∀ k (hk : k < L.length), cut (putParties L ++ L.flatMap h) (1 + L.length + k * (helloHead + sigBytes)) (helloHead + sigBytes) =
      h (L.getD k 0) := fun k hk => by
    have := cut_block h (putParties L) [] L (fun i hi => (hh i hi).1) hk (i := 1 + L.length + k * (helloHead + sigBytes))
      (by rw [length_putParties])
    rwa [List.append_nil, ← List.getD_eq_getElem _ 0] at this
  simp only [batchOf, p, o, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos ⟨count.1, count.2.1, fun k hk => by
    rw [c k hk]; exact (hh _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)).2⟩]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
/-- The coordinator keeps all dealers and sends the test. -/
theorem dealt_ok (hK : K.Fine O) (hL : K.Linked O) {σ} (hσ : K.Heads O σ) (fit : K.x.kind = .sign → K.x.fit K.size ≠ 0) {d : Lead}
    (hc : K.Calm d) (hd : K.Caught d) : ∃ headers seals,
    let e := Lead.round { d with headers, seals, view := K.x.firstView O E K.B K.L.length (K.body O σ) } (K.x.program H E K.size 0 0)
    e.request = K.all ∧ d.dealt O H E (K.L.map fun j => (j, 1 :: (K.deal O j).header ++ σ j ++ (K.deal O j).parcels.flatten)) =
      e.send (2 :: K.body O σ) (K.L.map fun l => K.mine O l ++ K.all.bytes) .running := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ → Bytes, ∀ j, 1 :: (K.deal O j).header ++ σ j ++ (K.deal O j).parcels.flatten = b j := ⟨_, fun _ => rfl⟩
  simp only [hb]
  have eb (j) : b j = 1 :: ((K.deal O j).header ++ σ j) ++ K.L.flatMap (K.parcel O j) ++ [] := by
    rw [← hb, deal_parcels hL]; simp [List.flatMap_def]
  have l1 (j) (hj : j ∈ K.L) : (1 :: ((K.deal O j).header ++ σ j) : Bytes).length = 1 + K.B.headerLen + sigBytes := by
    simp [header_length hK hL hj, (hσ j hj).1]; omega
  have pl (j) (hj : j ∈ K.L) (l : List ℕ) (hl : ∀ a ∈ l, a ∈ K.L) : (l.map fun a => (K.parcel O j a).length) = l.map (K.B.parcelLen j) :=
    List.map_congr_left fun a ha => parcel_length hK hL hj (hl a ha)
  have pa (j) (hj : j ∈ K.L) (l) (hl : l ∈ K.L) : d.parcel j (b j) l = K.parcel O j l := by
    have := cut_flatMap_at (K.parcel O j) (1 :: ((K.deal O j).header ++ σ j)) [] K.L (List.idxOf_lt_length_of_mem hl)
      (i := d.parcelAt j (d.place l)) (n := d.batch.parcelLen j l)
      (by rw [l1 j hj, pl j hj _ fun a ha => List.mem_of_mem_take ha, Lead.parcelAt, Lead.place, hc.batch])
      (by rw [List.getElem_idxOf, hc.batch, parcel_length hK hL hj hl])
    rwa [← eb, List.getElem_idxOf] at this
  have c1 (j) (hj : j ∈ K.L) : cut (b j) 1 K.B.headerLen = (K.deal O j).header := by
    rw [eb]; simpa using cut_mid [1] (K.deal O j).header (σ j ++ K.L.flatMap (K.parcel O j)) rfl (header_length hK hL hj).symm
  have c2 (j) (hj : j ∈ K.L) : cut (b j) (1 + K.B.headerLen) sigBytes = σ j := by
    rw [eb]; simpa using cut_mid (1 :: (K.deal O j).header) (σ j) (K.L.flatMap (K.parcel O j)) (i := 1 + K.B.headerLen)
      (by simp [header_length hK hL hj, add_comm]) (hσ j hj).1.symm
  have c3 (j) (hj : j ∈ K.L) : cut (b j) 1 (K.B.headerLen + sigBytes) = (K.deal O j).header ++ σ j := by
    rw [eb]; simpa using cut_mid [1] ((K.deal O j).header ++ σ j) (K.L.flatMap (K.parcel O j)) rfl (n := K.B.headerLen + sigBytes)
      (by simp [header_length hK hL hj, (hσ j hj).1])
  have ok (j) (hj : j ∈ K.L) : d.Dealt O j (b j) := by
    simp only [Lead.Dealt, hc.batch, hc.task, c1 j hj, c2 j hj]
    refine ⟨by rw [eb]; rfl, ?_, (hσ j hj).2, fun l hl ne => by rw [pa j hj l hl]; exact parcel_fits hK hL hj hl ne⟩
    rw [eb, List.append_nil, List.length_append, l1 j hj, List.length_flatMap, pl j hj _ fun _ h => h, Lead.parcelAt, hc.batch, List.take_length]
  have g : (K.L.map fun j => (j, b j)).filter (fun x => d.Dealt O x.1 x.2) = K.L.map fun j => (j, b j) :=
    List.filter_eq_self.2 fun x hx => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; simpa using ok j hj
  have g' : (K.L.map fun j => (j, b j)).filter (fun x => ¬ d.Dealt O x.1 x.2) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; simpa using ok j hj
  have n0 : d.name [] = d := rfl
  have bd : putParties K.L ++ (K.L.map fun j => (j, b j)).flatMap (fun x => cut x.2 1 (K.B.headerLen + sigBytes)) = K.body O σ := by
    rw [List.flatMap_map, Cast.body]; exact congrArg _ (List.flatMap_congr c3)
  have req : ∀ headers seals view P, (Lead.round { d with headers, seals, view } P).request = K.all := fun headers seals view P => by
    have := (present_all (d := { d with headers, seals, view }) ⟨hc.task, hc.batch, hc.members, hc.side, hc.objections, hc.lied,
      hc.silent, hc.away, hc.behind, hc.seen⟩ hd).2
    show Request.mk (Lead.steady { d with headers, seals, view }) (upTo d.members.length) = _
    rw [this, hc.members]; rfl
  have fst : (K.L.map fun j => (j, b j)).map (·.1) = d.members := by simp [hc.members, Function.comp_def]
  refine ⟨(K.L.map fun j => (j, b j)).map (cut ·.2 1 d.batch.headerLen), (K.L.map fun j => (j, b j)).map fun x =>
    d.batch.listed.flatMap fun l => if l = x.1 then zeros sealBytes else (d.parcel x.1 x.2 l).take sealBytes, req .., ?_⟩
  unfold Lead.dealt
  simp only [g, g', List.map_nil, n0, fst]
  rw [if_neg (by
    rw [hc.task, hc.batch, List.length_map]
    exact fun h => h.elim (fun h => absurd hK.many.2 (by omega)) fun h => fit h.1 h.2), if_neg (by
    rw [req]; have := hK.many; show ¬ K.L.length ≤ 2 * d.batch.f; rw [hc.batch]; omega)]
  have own : ((K.L.map fun j => (j, b j)).map fun l => ((K.L.map fun j => (j, b j)).flatMap fun x => d.parcel x.1 x.2 l.1) ++ K.all.bytes) =
      K.L.map fun l => K.mine O l ++ K.all.bytes := by
    rw [List.map_map]
    refine List.map_congr_left fun l hl => ?_
    simp only [Function.comp, List.flatMap_map, Cast.mine]
    exact congrArg (· ++ _) (List.flatMap_congr fun j hj => pa j hj l hl)
  have e1 : d.task.firstView O E d.batch (K.L.map fun j => (j, b j)).length (putParties d.members ++
      (K.L.map fun j => (j, b j)).flatMap fun x => cut x.2 1 (d.batch.headerLen + sigBytes)) =
      K.x.firstView O E K.B K.L.length (K.body O σ) := by rw [hc.task, hc.batch, hc.members, List.length_map, bd]
  have e2 : d.task.program H E ((d.batch.len - 16) * ((K.L.map fun j => (j, b j)).length - d.batch.f)) 0 0 =
      K.x.program H E K.size 0 0 := by rw [hc.task, hc.batch, List.length_map]; rfl
  have e3 : putParties d.members ++ ((K.L.map fun j => (j, b j)).flatMap fun x => cut x.2 1 (d.batch.headerLen + sigBytes)) =
      K.body O σ := by rw [hc.batch, hc.members, bd]
  rw [req, ← own, e1, e2, e3]
  rfl
theorem filter_here {l here : List ℕ} {p : ℕ → Bool} (sub : here.Sublist l) (nd : l.Nodup) (h : ∀ i ∈ l, p i = true ↔ i ∈ here) :
    l.filter p = here := by
  induction sub with
  | slnil => rfl
  | @cons a b x s ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.filter_cons_of_neg fun e => n1 (s.subset ((h x (by simp)).1 e))]
    exact ih n2 fun i hi => h i (by simp [hi])
  | @cons_cons a b x s ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.filter_cons_of_pos ((h x (by simp)).2 (by simp)), ih n2 fun i hi => ?_]
    rw [h i (by simp [hi]), List.mem_cons, or_iff_right fun e : i = x => n1 (e ▸ hi)]
/-- The parties `here` join, the first `T + f` of them are listed, all of them deal, and the test brings them to the first node of the program,
which is any node on pairs whose parts are the programs of the members and of the coordinator. -/
theorem start_step {x me link fresh here} (hO : Sound O) (h : Committed O x me link fresh here)
    (held : ℕ → Option Share) (s1 : ℕ → Vec 5 Fq) (hh : ∀ i, match x.sharing with
      | none => held i = none ∧ s1 i = 0
      | some s => held i = some ⟨s, x.who.name O, i, x.wide, s1 i, link i⟩) :
    ∃ c xs, start O x me link fresh held here = some (c, xs) ∧ (c.batch.listed = here.take (x.who.T + x.who.f) ∧ c.log.length = 1) ∧
      let K : Cast := ⟨x, c.batch, me, link, fresh⟩; let n := (K.B.len - 16) * (K.L.length - K.B.f)
      K.Fine O ∧ (x.kind = .sign → x.fit n = x.attempts) ∧ ∀ M : Plan Two, ((∃ v k, M = .sum v k) ∨ ∃ k, M = .echo k) →
        Headed O x me link fresh c.batch → M.map Prod.snd = x.program H E n 0 0 →
        (∀ i ∈ K.L, M.map (pt i) = x.program H E n (s1 i) fun t => (K.tapePoly O t).eval (i : Fq)) →
        ∃ c' xs', round O H E Ends dec assemble me c xs = (.next, c', xs') ∧ K.Ready O H E Ends c' xs' c'.view M false 0 none ∧
          c'.log.length = 2 ∧ c'.set = [] ∧ c'.tried = 0 := by
  have V := h.valid.1
  obtain ⟨v1, v2, v3, v4, -⟩ := V
  have ins : ∀ i ∈ here, i ∈ x.who.all := fun i hi => h.enough.1.subset hi
  have mem : ∀ i ∈ here, 1 ≤ i ∧ i ≤ 128 := fun i hi => by have := mem_upTo.1 (ins i hi); omega
  have joins : ∀ i ∈ here, ∃ z : Member × Bytes, join O (me i) x i (link i) (held i) (fresh i) = some z ∧ z.1.task = x ∧
      z.1.me = i ∧ z.1.link = link i ∧ z.1.hedge = O.hedgeSeed (link i) (fresh i) (x.name O) ∧ z.1.hello = z.2 ∧ z.1.s1 = s1 i ∧
      z.1.seen = 0 ∧ z.1.phase = .hello (O.batchSeed (link i) (fresh i) (x.name O)) ∧ z.1.approved = none ∧ z.1.stored = none ∧
      Hails O x i z.2 := fun i hi => by
    have a := hh i
    refine ⟨_, if_pos ⟨h.valid, ins i hi, (h.keys i hi).1, (h.keys i hi).2, ?cond⟩, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
    case cond =>
      cases e : x.sharing <;> rw [e] at a
      · exact a.1
      · exact ⟨_, a, rfl, rfl, rfl, rfl⟩
    · cases e : x.sharing <;> rw [e] at a
      · exact a.2.symm
      · rw [a]; rfl
    · obtain ⟨s, l⟩ := h.hellos i hi 0
      have n := (hO.long.2.2.2 (link i) (fresh i) (x.name O)).2
      have k := hO.kem _ n.2
      have hl : (O.nonce (link i) (fresh i) (x.name O) ++ O.kemKey (O.spareSeed (link i) (fresh i) (x.name O))).length = helloHead := by
        simp [n.1, k.2, kemBytes, helloHead]
      refine ⟨by rw [List.length_append, hl, l], by rw [cut_mid _ _ _ n.1.symm k.2.symm]; exact k.1, ?_⟩
      rw [List.take_left' hl, List.drop_left' hl]; exact s
  haveI : Nonempty (Member × Bytes) := ⟨(replayed x 0 ⟨[], [], [], [], 0, 0⟩ [] ⟨[], [], []⟩ [], [])⟩
  choose! z hz using joins
  obtain ⟨L, hL⟩ : ∃ L, here.take (x.who.T + x.who.f) = L := ⟨_, rfl⟩
  have sub : ∀ i ∈ L, i ∈ here := fun i hi => List.mem_of_mem_take (hL ▸ hi)
  have lenA : x.who.all.length = x.who.keys.length := by simp [Committee.all, upTo]
  have lenH : x.who.T ≤ here.length ∧ here.length ≤ x.who.keys.length := ⟨h.enough.2, lenA ▸ h.enough.1.length_le⟩
  have lenL : L.length = min (x.who.T + x.who.f) here.length := by rw [← hL, List.length_take]
  have riseA : x.who.all.Pairwise (· < ·) := List.pairwise_lt_range' (s := 1) (n := x.who.keys.length)
  have rise : L.Pairwise (· < ·) := hL ▸ (riseA.sublist h.enough.1).sublist (List.take_sublist ..)
  obtain ⟨B, hB, b1, b2, b3, b4, sb, b5⟩ := batchOf_ok (O := O) (x := x) rise (fun i hi => ⟨(mem i (sub i hi)).1, by have := mem i (sub i hi); omega,
    ins i (sub i hi)⟩) (by omega) (fun i => (z i).2) fun i hi => (hz i (sub i hi)).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨y, hy⟩ : ∃ y : ℕ → Option (Member × Bytes), y = fun i => if i ∈ here then join O (me i) x i (link i) (held i) (fresh i) else none := ⟨_, rfl⟩
  have yz : ∀ i ∈ here, y i = some (z i) := fun i hi => by rw [hy]; exact (if_pos hi).trans (hz i hi).1
  have hel : ∀ i ∈ here, (x.who.all.map fun i => (y i).map (·.2)).getD (i - 1) none =
      some (z i).2 := fun i hi => by rw [Committee.all, getD_upTo _ _ (ins i hi), yz i hi]; rfl
  have no : ∀ k, (x.who.all.map fun _ => false).getD k false = false := fun k => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases x.who.all[k]? <;> rfl
  have no' : ∀ k, (L.map fun _ => false).getD k false = false := fun k => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases L[k]? <;> rfl
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Lead, c₀ = ⟨x, ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩, B, L, [], [], [], [],
    L.map fun _ => 0, L.map fun _ => 0, L.map fun _ => false, L.map fun _ => false, zeros 64, .none, [], [], (0, [], 0), .dealing, .stop,
    false, 0, [], ⟨[], []⟩, [], 0, [], (zeros 64, .stop)⟩ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = putParties L ++ L.flatMap fun i => (z i).2 := ⟨_, rfl⟩
  have ld : lead O x ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩
      (x.who.all.map fun i => (y i).map (·.2)) = some (c₀.send (1 :: s) [] .dealing).2 := by
    have fm : (L.flatMap fun i => ((x.who.all.map fun i => (y i).map (·.2)).getD (i - 1) none).getD []) =
        L.flatMap fun i => (z i).2 := List.flatMap_congr fun i hi => by rw [hel i (sub i hi)]; rfl
    unfold lead
    rw [if_neg (not_not.2 ⟨h.valid, by simp [lenA], by simp⟩)]
    dsimp only
    rw [filter_here h.enough.1 (riseA.imp ne_of_lt) fun i hi => by
      simp only [decide_eq_true_eq, no]
      refine ⟨fun ⟨_, _, _, b, hb, _⟩ => by_contra fun out => ?_, fun hi => ⟨by simp, by simp, by simp, _, hel i hi, (hz i hi).2.2.2.2.2.2.2.2.2.2.2⟩⟩
      rw [Committee.all, getD_upTo _ _ hi, hy] at hb
      simp [out] at hb]
    simp only [hL, fm, List.filter_nil, List.flatten_nil, List.append_nil, hB, hs, hc₀]
    rfl
  obtain ⟨a, l, hal⟩ : ∃ a l, here.map z = a :: l := List.exists_cons_of_length_pos (by simp only [List.length_map]; omega)
  have mz : here.mapM y = some (a :: l) := hal ▸ mapM_some_at _ z _ yz
  have bat : (c₀.send (1 :: s) [] .dealing).2.batch = B := by rw [hc₀]; rfl
  refine ⟨(c₀.send (1 :: s) [] .dealing).2, fun i => ((y i).getD a).1, by subst hy; simp only [start, ld, mz]; rfl,
    ⟨by rw [bat, b1, hL], by rw [hc₀]; rfl⟩, ?_⟩
  rw [bat]
  intro K n
  have eL : K.L = L := b1
  have hK : K.Fine O := ⟨hO, (congrArg _ b5).trans (hO.long.1 ..), eL ▸ rise, fun i hi => ⟨(mem i (sub i (eL ▸ hi))).1, (mem i (sub i (eL ▸ hi))).2, ins i (sub i (eL ▸ hi))⟩, b3,
    b3 ▸ v1, b3 ▸ v2, by rw [eL]; show x.who.T ≤ _; omega⟩
  have lens : 0 < x.suite.len ∧ x.suite.len ≤ 155759 := by unfold Task.suite; split_ifs <;> decide
  have fits : x.kind = .sign → x.fit n = x.attempts := fun hk => by
    have pos : 0 < L.length - x.who.f := by omega
    have := le_smul_ceilDiv (b := x.values) pos
    have en : n = (x.values ⌈/⌉ (L.length - x.who.f)) * (L.length - x.who.f) := by
      show (B.len - 16) * (B.listed.length - B.f) = _
      rw [b4, b1, b3, Nat.add_sub_cancel, Task.rows, if_pos hk]
    rw [smul_eq_mul, mul_comm, ← en, show x.values = 2944 + x.attempts * x.suite.len by rw [Task.values, hk]] at this
    exact min_eq_left ((Nat.le_div_iff_mul_le lens.1).2 (by omega))
  have hLk : K.Linked O := by
    refine ⟨b2, ?_, fun i hi l hl => h.links i (sub i (eL ▸ hi)) l (sub l (eL ▸ hl))⟩
    show B.len ≤ _
    have := rows_le_values x L.length
    have : x.values ≤ 2944 + 64 * 155759 := by
      unfold Task.values
      cases e : x.kind
      · simp
      · have := (h.valid.2.2.2.2.2.2 e).2.1; exact Nat.add_le_add_left (Nat.mul_le_mul this lens.2) _
      · cases e' : x.target with
        | none => simp
        | some c => obtain ⟨⟨-, a, b, d, -⟩, -⟩ := h.valid.2.2.1 c e'; simp only [Option.elim_some]; omega
    omega
  refine ⟨hK, fits, fun M hM hd h0 hpt => ?_⟩
  have fit : K.x.kind = .sign → K.x.fit K.size ≠ 0 := fun hk => by
    have := fits hk; have := (h.valid.2.2.2.2.2.2 hk).1
    show x.fit n ≠ 0
    omega
  have calm₀ : K.Calm c₀ := by rw [hc₀]; exact ⟨rfl, rfl, b1.symm, rfl, rfl, no, no, no', no', by simp [eL]⟩
  have caught₀ : K.Caught c₀ := fun i hi => by
    have : ∀ k, (L.map fun _ => 0).getD k 0 = 0 := fun k => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases L[k]? <;> rfl
    rw [hc₀]; exact this _
  have calm : K.Calm (c₀.send (1 :: s) [] .dealing).2 := ⟨calm₀.task, calm₀.batch, calm₀.members, calm₀.side, calm₀.objections, calm₀.lied,
    calm₀.silent, calm₀.away, calm₀.behind, calm₀.seen⟩
  have few := hK.few
  have ls : s.length = 1 + L.length + L.length * (helloHead + sigBytes) := by
    rw [hs, List.length_append, length_putParties, length_flat fun i hi => (hz i (sub i hi)).2.2.2.2.2.2.2.2.2.2.2.1]
  -- each member deals
  have deals : ∀ i ∈ K.L, ∃ w : Bytes × Member, (((y i).getD a).1.step O H E Ends (some (K.me i))
      (delivery (c₀.send (1 :: s) [] .dealing).2 i) = (.ok (1 :: (K.deal O i).header ++ w.1 ++ (K.deal O i).parcels.flatten), w.2)) ∧
      (w.1.length = sigBytes ∧ K.x.who.signed O i "gyre/header" (K.B.named O 14 i (K.deal O i).header) w.1) ∧ K.Is O i w.2 ∧
      w.2.phase = .dealt (K.deal O i).header (K.deal O i).own [] ∧ w.2.seen = 1 ∧ w.2.approved = none ∧ w.2.stored = none ∧
      w.2.s1 = s1 i := fun i hi => by
    have hi' := sub i (eL ▸ hi)
    obtain ⟨-, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩ := hz i hi'
    have ez : (y i).getD a = z i := by rw [yz i hi']; rfl
    have el : c₀.log.length = (z i).1.seen := by rw [z7, hc₀]; rfl
    rw [ez, delivery_send calm₀ caught₀ _ _ _ hi, List.getD_nil, List.append_nil, el]
    obtain ⟨rep, y, e, σ, rfl, q⟩ := step_one (O := O) (H := H) (E := E) (Ends := Ends) (x := (z i).1) (me := K.me i) (kind := 1) (body := s)
      (Q := fun rep y => ∃ σ, rep = 1 :: (K.deal O i).header ++ σ ++ (K.deal O i).parcels.flatten ∧
        (σ.length = sigBytes ∧ K.x.who.signed O i "gyre/header" (K.B.named O 14 i (K.deal O i).header) σ) ∧ K.Is O i y ∧
        y.phase = .dealt (K.deal O i).header (K.deal O i).own [] ∧ y.seen = 1 ∧ y.approved = none ∧ y.stored = none ∧ y.s1 = s1 i)
      (by omega) (by rw [ls, ← eL]; simp only [helloHead, sigBytes]; omega) fun calls => by
        have own : cut s (1 + B.listed.length + B.listed.idxOf i * (helloHead + sigBytes)) helloHead = (z i).2.take helloHead := by
          have := cut_block (fun i => (z i).2) (putParties L) [] L (fun i hi => (hz i (sub i hi)).2.2.2.2.2.2.2.2.2.2.2.1)
            (List.idxOf_lt_length_of_mem (eL ▸ hi)) (i := 1 + L.length + L.idxOf i * (helloHead + sigBytes)) (by rw [length_putParties])
          rw [List.append_nil, ← hs, List.getElem_idxOf] at this
          rw [← this, cut_cut _ _ _ _ (by simp), b1]
        have sg := hd i hi calls
        simp only [Member.handle, z8, Member.start, z1, z2, z3, z4, z5, show batchOf O x s = some B from hs ▸ hB, show ((1 : Fin 256) : ℕ) = 1 from rfl]
        rw [if_neg (by rw [own]; simpa using hi)]
        exact ⟨_, _, rfl, _, rfl, ⟨sg.2, sg.1⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, congrArg (· + 1) z7, z9, z10, z6⟩
    exact ⟨(σ, y), e, q⟩
  have hl : K.B.headerLen ≤ 12000 := by
    have := hK.many
    simp only [Batch.headerLen, packedLen, Cast.L] at *; omega
  have thin₀ : Thin (c₀.send (1 :: s) [] .dealing).2 := Thin.send (by rw [hc₀]; exact ⟨nofun, rfl⟩) _
    (by rw [List.length_cons, ls, ← eL]; simp only [helloHead, sigBytes]; omega) (by simp) (by simp)
  haveI : Nonempty (Bytes × Member) := ⟨([], (z 0).1)⟩
  choose! w hw using deals
  have heads : K.Heads O fun i => (w i).1 := fun i hi => (hw i hi).2.1
  obtain ⟨d, ys, hd', hy, e⟩ := round_calm (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hK
    (xs := fun i => ((y i).getD a).1) calm (by simp [Lead.send, hc₀]) thin₀ (fun i hi => by
      rw [show (y i).getD a = z i by rw [yz i (sub i (eL ▸ hi))]; rfl]; exact (hz i (sub i (eL ▸ hi))).2.2.2.2.2.2.2.2.2.2.1)
    (by simp [Lead.send]) (by simp [Lead.send])
    (fun i => 1 :: (K.deal O i).header ++ (w i).1 ++ (K.deal O i).parcels.flatten) (fun i => (w i).2) (fun i hi => (hw i hi).1)
    fun i hi => by rw [(hw i hi).2.2.2.2.2.2.1]; exact ⟨1, _, rfl, plain (by decide), by
      have m := List.sum_le_card_nsmul (K.L.map fun j => (K.parcel O i j).length) (1664 + 28750000) fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have := hLk.len
        simp only [parcel_length hK hLk hi hj, Batch.parcelLen, parcelHead, packedLen]; split_ifs <;> omega
      rw [List.length_map, smul_eq_mul] at m
      show ((K.deal O i).header ++ (w i).1 ++ (K.deal O i).parcels.flatten).length < _
      rw [List.length_append, List.length_append, header_length hK hLk hi, (hw i hi).2.1.1, deal_parcels hLk, List.length_flatten, List.map_map]
      simp only [Function.comp_def, sigBytes]; omega⟩
  rw [List.map_congr_left (g := fun i => (i, 1 :: (K.deal O i).header ++ (w i).1 ++ (K.deal O i).parcels.flatten)) fun i hi => by
    rw [(hw i hi).2.2.2.2.2.2.1]; rfl] at e
  have dm : d.mode = .dealing ∧ d.locked = false ∧ d.shown = 0 ∧ d.set = [] ∧ d.tried = 0 := by
    rw [hd'.eq, hc₀]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have dl : d.log.length = 1 := by rw [hd'.len, hc₀]; rfl
  obtain ⟨headers, seals, r1, r2⟩ := dealt_ok (H := H) (E := E) hK hLk heads fit hd'.calm hd'.caught
  have ds : ∀ a, dispatch H E O Ends dec assemble d a = d.dealt O H E a := fun a => by simp only [dispatch, dm.1]
  simp only [ds, r2] at e
  have hc := hd'.calm
  generalize hg : Lead.round { d with headers, seals, view := K.x.firstView O E K.B K.L.length (K.body O fun i => (w i).1) }
    (K.x.program H E K.size 0 0) = g at e r1
  have cg : K.Calm g := hg ▸ ⟨hc.task, hc.batch, hc.members, hc.side, hc.objections, hc.lied, hc.silent, hc.away, hc.behind, hc.seen⟩
  have tg : K.Caught g := hg ▸ hd'.caught
  have gv : g.view = K.x.firstView O E K.B K.L.length (K.body O fun i => (w i).1) := hg ▸ rfl
  have gl : g.log.length = 1 := hg ▸ dl
  have gp : g.plan = M.map Prod.snd ∧ ∀ v k, M = .sum v k → g.sums = v.map fun _ => 0 := by
    rw [← hg, show K.x.program H E K.size 0 0 = M.map Prod.snd from h0.symm]
    exact ⟨rfl, by rintro v k rfl; simp only [Lead.round, Plan.map, List.map_map]; rfl⟩
  have short : ∀ i ∈ K.L, (K.body O (fun i => (w i).1) ++ K.mine O i ++ K.all.bytes).length < 2 ^ 32 - 1 := fun i hi => by
    have m := List.sum_le_card_nsmul (K.L.map (K.B.parcelLen · i)) (1664 + 28750000) fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      have := hLk.len
      simp only [Batch.parcelLen, parcelHead, packedLen]; split_ifs <;> omega
    have := Nat.mul_le_mul few (show 1 + K.B.headerLen + sigBytes ≤ 17000 by simp only [sigBytes]; omega)
    rw [List.length_map, smul_eq_mul] at m
    rw [List.length_append, List.length_append, body_length hK hLk heads, mine_length hK hLk hi, length_all]
    omega
  refine ⟨_, ys, e, ⟨⟨cg.task, cg.batch, cg.members, cg.side, cg.objections, cg.lied, cg.silent, cg.away, cg.behind, cg.seen⟩, rfl, rfl,
    gp.1, hg ▸ dm.2.1, hg ▸ dm.2.2.1, by simp [Lead.send, gl], Thin.send (hg ▸ hd'.thin thin₀) _ (by
      have := short _ (List.getElem_mem (show 0 < K.L.length by have := hK.many; omega)); simp only [List.length_append, List.length_cons] at this ⊢; omega)
      (by simpa using few) (fun b hb => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb; have := short j hj; simp only [List.length_append] at this ⊢; omega),
    fun i hi => hy i hi ▸ (hw i hi).2.2.2.2.2.2.1, fun v' k' ev => ?_, fun i hi => ?_⟩, by simp [Lead.send, gl],
    hg ▸ dm.2.2.2.1, hg ▸ dm.2.2.2.2⟩
  · exact ⟨gp.2 _ _ ev, r1⟩
  obtain ⟨-, -, y1, y2, y3, y4, y5, y6⟩ := hw i hi
  have eo : (K.L.map fun l => K.mine O l ++ K.all.bytes).getD (K.L.idxOf i) [] = K.mine O i ++ K.all.bytes := by
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hi), List.getElem_map, List.getElem_idxOf]
  rw [hy i hi, delivery_send cg tg _ _ _ hi, eo, gl, ← y3, List.cons_append, ← List.append_assoc]
  refine step_one (kind := 2) (by omega) (short i hi) fun calls => ?_
  have is : K.Is O i { (w i).2 with calls, last := true } := ⟨y1.task, y1.me, y1.link, y1.seed, y1.batch, y1.hedge⟩
  have tp : tape K.L (K.L.map (K.point O · i)) K.B.f = fun t => (K.tapePoly O t).eval (i : Fq) := funext (tape_point hK i)
  have ts := test_ok (H := H) (E := E) (Ends := Ends) hK hLk heads hi is fit { K.me i with fresh := O.hedge (w i).2.hedge calls }
  rw [tp, show Member.s1 { (w i).2 with calls, last := true } = s1 i from y6,
    show K.x.program H E K.size (s1 i) _ = M.map (pt i) from (hpt i hi).symm] at ts
  have hnd : ∀ (y : Member) a o me b, y.phase = .dealt a o [] → y.handle O H E Ends me 2 b = y.test O H E Ends me a o [] b :=
    fun y a o me b e => by simp only [Member.handle, e]
  refine ⟨_, _, (hnd { (w i).2 with calls, last := true } _ _ _ _ y2).trans ts, ?_⟩
  have := entered (E := E) (Ends := Ends) hK is y4 y5 rfl (id := { K.me i with fresh := O.hedge (w i).2.hedge calls })
    (K.x.firstView O E K.B K.L.length (K.body O fun i => (w i).1)) .stop (M.map (pt i)) false 0
    (by rcases hM with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [shownOn, Plan.map]) K.all (fun _ _ _ => rfl)
    (by rcases hM with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Plan.map]) (by rcases hM with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Plan.map])
    (by rcases hM with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Plan.map])
  rw [show shownOn (M.map (pt i)) false 0 = 0 by rcases hM with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl] at this
  rw [show (g.send _ _ _).2.view = _ from gv, show (g.send _ _ _).2.log.length = (w i).2.seen + 1 by simp [Lead.send, gl, y3]]
  exact this
end Gyre.Party
