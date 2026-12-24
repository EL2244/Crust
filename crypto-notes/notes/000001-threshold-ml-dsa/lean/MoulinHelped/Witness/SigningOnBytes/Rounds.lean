import MoulinHelped.Witness.OnBytes.RunIdealPhase
import MoulinHelped.Witness.OnBytes.RunScriptTight
import MoulinHelped.Witness.SigningOnBytes.Here
import MoulinHelped.Witness.SigningOnBytes.Lap
open Moulin.Proof MoulinHelped.Approvals.Wit.Pass MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.ByteMove.Run.Gate
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.Ideal (code table code_view home_zero seats seats_length begun Fresh' at_seat dg_mark)
open MoulinHelped.ByteMove.Run.Walk (cut_eq heard_eq shape cutOf)

variable (rid : Dig)
def dgm (n : ℕ) : Bytes := List.ofFn (Ideal.mark rid (.ofNat 256 n))
def viewIn (n : ℕ) (common : Bytes) : Bytes := encode [label "view", dgm rid n, common]
theorem code_viewIn (n common) : code rid (viewIn rid n common) = .ofNat 256 (n + 1) := by
  rw [viewIn, dgm, code_view]; ext; simp [Fin.val_add]
theorem view_dgm (n common) : hashOf (table rid) "view" [dgm rid n, common] = dgm rid (n + 1) :=
  congrArg (fun c => List.ofFn (Ideal.mark rid c)) (code_viewIn rid n common)
theorem mask_dgm (l) : hashOf (table rid) "mask" l = dgm rid 203 := by
  have : code rid (encode (label "mask" :: l)) = 203 := by
    rw [code, dif_neg fun ⟨_, _, _, e⟩ => Ideal.label_ne e, if_neg fun ⟨_, e⟩ => Ideal.label_ne e, if_neg fun ⟨_, e⟩ => Ideal.label_ne e,
      if_neg fun ⟨_, e⟩ => Ideal.label_ne e, if_neg fun ⟨_, e⟩ => Ideal.label_ne e, if_neg fun ⟨_, e⟩ => Ideal.label_ne e]
  exact congrArg (fun c => List.ofFn (Ideal.mark rid c)) this
theorem far_dgm {n} (u : n = 100 ∨ n = 203) : (dgm rid n).length = 64 ∧ (dgm rid n).getD 0 0 ≠ (List.ofFn rid).headD 0 := by
  refine ⟨List.length_ofFn, ?_⟩
  rcases u with rfl | rfl <;> simp [dgm, Ideal.mark, List.ofFn_succ] <;> decide
structure Tr (c : ℕ) (parts : List Bytes) (mk : Bool) (r₀ : Report) (j : Sit) (n : ℕ) (τ : Trace Tri) : Prop where
  (live : τ.live) (seat : τ.party = j) (parts : τ.parts = parts) (n' : τ.n = n) (dg : n ≠ 0 → τ.digest = dgm rid (c + n)) (makes : τ.makes = mk)
  (joins : τ.joins = mk) (new : τ.new = r₀.committee) (name : τ.r.name = if mk then [] else r₀.name) (rho : mk → 25 ≤ n → τ.r.rho = r₀.rho)
  lst : mk → 27 ≤ n → τ.r.t = r₀.t
variable {rid}
theorem Tr.next {c parts mk r₀ j n τ a b} (T : Tr rid c parts mk r₀ j n τ)
    (first : n = 0 → hashOf (table rid) "rid" (parts ++ pieces (.replicate (a.length / 64) 64) a) = dgm rid c)
    (rho : mk → n = 24 → rhoOf (fun l => (τ.fitted a b 0 l).1) = r₀.rho)
    (lst : mk → n = 26 → (Moulin.Proof.reduced fun x => (τ.fitted a b (x % 2) (x / 2)).1) = r₀.t) :
    Tr rid c parts mk r₀ j (n + 1) (τ.next (table rid) a b) ∧ ∀ x ∈ τ.inputs (table rid) a, x = viewIn rid (c + n) a ∨
      n = 0 ∧ x = encode (label "rid" :: (parts ++ pieces (.replicate (a.length / 64) 64) a)) := by
  have D : (if τ.n = 0 then hashOf (table rid) "rid" (τ.parts ++ pieces (.replicate (a.length / 64) 64) a) else τ.digest) = dgm rid (c + n) := by
    rw [T.n', T.parts]; split_ifs with u
    exacts [u ▸ first u, T.dg u]
  refine ⟨⟨T.live, T.seat, T.parts, congrArg (· + 1) T.n', fun _ => (congrArg (hashOf _ "view" [·, a]) D).trans (view_dgm ..), T.makes, T.joins, T.new,
    by rw [← T.name]; simp only [Trace.next]; split_ifs <;> rfl, fun u v => ?_, fun u v => ?_⟩, fun x m => ?_⟩
  · simp only [Trace.next, T.makes, u, T.n', true_and]
    split_ifs with e e'
    exacts [rho u e, T.rho u (by omega), T.rho u (by omega)]
  · simp only [Trace.next, T.makes, u, T.n', true_and]
    rw [if_neg (by omega)]
    split_ifs with e
    exacts [by rw [← lst u e, T.seat, home_zero]; rfl, T.lst u (by omega)]
  · simp only [Trace.inputs] at m
    split_ifs at m D with u <;> simp only [List.mem_cons, List.not_mem_nil, or_false, D, T.parts] at m
    · rw [T.parts] at D; rw [D] at m; exact m.imp id fun e => ⟨T.n' ▸ u, e⟩
    · exact .inl m
theorem fitted_key {τ : Trace Tri} {j n} {B : Sit → Message Tri} {ν ct} (s : τ.party = j) (e : τ.n = n + 2) (hν : ∀ i, (ν i).length = 64) :
    τ.fitted (commonOf (.keygen 0) (at' (.keygen 0) (n + 2)) B ν) (privateOf (.keygen 0) (at' (.keygen 0) (n + 2)) B ct j) =
      coeffs (.keygen 0) (listOf (.keygen 0) (at' (.keygen 0) (n + 2)) B) := by
  have S := shape (t := .keygen 0) (.inl rfl)
  let l : Link Tri := { party := j, task := .keygen 0, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n + 2 }
  have c := cut_eq (l := l) (t := .keygen 0) (F := at' (.keygen 0) (n + 2)) (b := B) (ν := ν) (ct := ct) rfl rfl hν
    fun _ _ _ m _ => ((S.late _ _ m).2 _ _ rfl).elim
  have r := heard_eq (l := l) (w := { pk := fun _ => [] }) (t := .keygen 0) (F := at' (.keygen 0) (n + 2)) (b := B) (ν := ν) (ct := ct) (i := j)
    (first := none) rfl rfl ⟨by simp [l], fun m => (S.late _ _ m).1 rfl⟩ rfl
  rw [fitted_eq (l := l) (ρ := 0) rfl s (home_zero j) e rfl c, r]; rfl
theorem first_common {t : Task Tri} (k : Script.Kind t) {B ν} (hν : ∀ i, (ν i).length = 64) : let a := commonOf t (at' t 0) B ν
    pieces (.replicate (a.length / 64) 64) a = (univ.sort (· ≤ ·)).map ν := by
  intro a
  have e : a = ((univ.sort (· ≤ ·)).map ν).flatten := by
    have o : t.partyList ++ t.receiverList = univ.sort (· ≤ ·) := by simp [Task.partyList, Task.receiverList, k.old, k.new]
    rcases k with rfl | ⟨key, -, rfl⟩ <;> simp only [a, commonOf, at', ← o] <;> simp [Task.rounds, List.flatMap_def]
  have l : (univ.sort (· ≤ ·) : List Sit).length = 3 := by simp [trio]
  have : a.length / 64 = 3 := by
    rw [e, List.length_flatten, List.map_map, show List.length ∘ ν = fun _ => 64 from funext hν]; simp [l]
  rw [this, e]
  exact pieces_flatten _ _ (by rw [List.forall₂_map_right_iff, ← l, ← List.map_const', List.forall₂_map_left_iff]; simp [hν])

variable {S : Sc} (L : Low2 Below S.g (table rid)) (tab : Wit.Tab kit) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes) (f cl : Sit → ℕ)
  (c : ℕ) (mk : Bool) (r₀ : Report) (K : Bytes → Prop) (pk : Sit → Bytes) (len : ℕ)
structure Gt (n : ℕ) (D : Finset Sit) (d : Hosts Tri) (w : Wires Tri) : Prop where
  (seen : ∀ x ∈ d.seen, K x) (traces : ∀ j, ∃ τ ∈ d.traces[cl j]?, Tr rid c parts mk r₀ j (lvl n D j) τ) (rosters : d.committees = [(0, r₀.committee)])
  disk : ∀ e ∈ d.disk, e.2 = r₀ ∧ (mk → 31 ≤ lvl n D e.1)
  full : ∀ j, (mk → 31 ≤ lvl n D j) → (j, r₀) ∈ d.disk ∧ ∃ x ∈ w.stored, x.1 = j
  recs : ∀ x ∈ w.stored, x.2.1 = r₀.name ∧ x.2.2.1 = S.key
  wire : w.pk = pk ∧ w.committees = [(0, rosterOf pk, r₀.committee)] ∧ w.links.length = len ∧ d.traces.length = len
def Here (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Mid ν ct parts f cl L n D w m ∧
  Gt (rid := rid) (S := S) parts cl c mk r₀ K pk len n D d w ∧ (¬ mk → ∀ j, (j, S.key) ∈ (L.core m).2.reports)
structure Passes : Prop where
  (sd : OnBytes.Sound tab L.toLow) (fit : Fit ν parts f cl L) (rid' : ridOf ν (table rid) parts = dgm rid c)
  (sto : ∀ n, passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) ↔ mk ∧ n = 30) (old : r₀.origin = [])
  key : mk → S.t = .keygen 0 ∧ S.N = 9 ∧ c = 0 ∧ r₀.name = dgm rid 31 ∧ r₀.rho = rhoIn S.t (listOf S.t (at' S.t 24) (S.B 24)) ∧
    r₀.t = Moulin.Proof.reduced fun x => (coeffs S.t (listOf S.t (at' S.t 26) (S.B 26)) (x % 2) (x / 2)).1
  known : K (encode (label "rid" :: (parts ++ (univ.sort (· ≤ ·)).map ν))) ∧ K (keyIn S.g (table rid) r₀) ∧ K (imageIn S.g r₀) ∧
    ∀ n < passAt S.t + S.N, K (viewIn rid (c + n) (commonOf S.t (at' S.t n) (S.B n) ν))
variable {L tab ν ct parts f cl c mk r₀ K pk len}
theorem here_step (P : Passes L tab ν parts f cl c mk r₀ K) {n D j} (u : n < passAt S.t + S.N) (hj : j ∉ D)
    (H : Here L tab ν ct parts f cl c mk r₀ K pk len n D) : Here L tab ν ct parts f cl c mk r₀ K pk len n (insert j D) := by
  obtain ⟨d, w, m, r, md, g, rp⟩ := H
  have F := P.fit
  obtain ⟨y, w', m', l', mv, md', -, e1, e2, e3, rp', e4, wt, rd⟩ := md.step F u hj
  obtain ⟨τ, hτ, T⟩ := g.traces j
  rw [lvl_out hj] at T
  have sto : τ.stores ↔ mk ∧ n = 30 := by cases mk <;> simp [Trace.stores, T.makes, T.joins, T.n']
  have free : τ.stores → d.read kit (kit.host τ.party) τ.new = none := fun s => List.find?_eq_none.2 fun e me v => by
    have := (g.disk e me).2 (sto.1 s).1
    rw [show e.1 = j from (of_decide_eq_true v).1.trans T.seat, lvl_out hj] at this; have := (sto.1 s).2; omega
  have r' := gate_reply P.sd r hτ T.live free mv
  have lt := (List.getElem?_eq_some_iff.1 hτ).1
  have fit (i) (v : mk) (e : n = i + 2) : τ.fitted (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) =
      coeffs S.t (listOf S.t (at' S.t n) (S.B n)) := by rw [(P.key v).1, e]; exact fitted_key T.seat (T.n'.trans e) F.nonce
  obtain ⟨T', ins⟩ := T.next (a := commonOf S.t (at' S.t n) (S.B n) ν) (b := privateOf S.t (at' S.t n) (S.B n) ct j)
    (fun n0 => by subst n0; rw [first_common F.task F.nonce]; exact P.rid') (fun v e => by rw [fit 22 v e, (P.key v).2.2.2.2.1, e]; rfl)
    fun v e => by rw [fit 24 v e, (P.key v).2.2.2.2.2, e]
  have ins : ∀ x ∈ τ.inputs (table rid) (commonOf S.t (at' S.t n) (S.B n) ν) ++ d.seen, K x := fun x m => (List.mem_append.1 m).elim (fun m => by
    rcases ins x m with rfl | ⟨rfl, rfl⟩
    exacts [P.known.2.2.2 n u, by rw [first_common F.task F.nonce]; exact P.known.1]) (g.seen x)
  generalize hτ' : τ.next (table rid) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) = τ' at T'
  have tr (i) : ∃ x ∈ (d.traces.set (cl j) τ')[cl i]?, Tr rid c parts mk r₀ i (lvl n (insert j D) i) x := by
    by_cases e : i = j
    · subst e; exact ⟨_, List.getElem?_set_self lt, lvl_self i ▸ T'⟩
    · rw [List.getElem?_set_ne (F.apart.ne (Ne.symm e)), lvl_other e]; exact g.traces i
  have wire : w'.pk = pk ∧ w'.committees = [(0, rosterOf pk, r₀.committee)] ∧ w'.links.length = len :=
    ⟨e1.trans g.wire.1, e2.trans g.wire.2.1, by rw [e3, List.length_set, g.wire.2.2.1]⟩
  have old {i} (e : mk → 31 ≤ lvl n D i) : mk → 31 ≤ lvl n (insert j D) i := fun a => by
    have := e a; by_cases e' : i = j
    · subst e'; rw [lvl_out hj] at this; rw [lvl_self]; omega
    · rwa [lvl_other e']
  refine ⟨_, w', m', r', md', ?_, fun v i => rp' (rp v i)⟩
  by_cases s : mk ∧ n = 30
  · obtain ⟨ht, hN, c0, nm, -⟩ := P.key s.1
    rw [if_pos ((P.sto n).2 s)] at e4
    have ny : 1 < y.length := by
      have pa : passAt S.t = 23 := by rw [ht]; rfl
      have := (rd (by omega)).1 "stored" S.t.partyList S.t.partyList [] [] (by
        rw [Link.fields, if_pos wt.2.2.2.2.1, wt.2.2.2.1, wt.2.1, s.2, ht]; rfl) (Script.Kind.olds F.task _)
      rw [List.length_erase_of_mem (Script.Kind.olds F.task _), Task.partyList, Script.Kind.old F.task, length_sort, card_fin] at this
      exact lt_of_lt_of_le (by decide) this
    rw [Held.replied, if_pos (by simp [sto, s, ny])]
    simp only [hτ']
    have er : (⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩ : Report) = r₀ := by
      rw [T'.rho s.1 (by omega), T'.lst s.1 (by omega), T'.dg (by omega), T.new, s.2, c0, ← nm, T'.name, if_pos s.1, ← P.old]
    rw [er, T.seat]
    have lj : 31 ≤ lvl n (insert j D) j := by rw [lvl_self, s.2]
    have nd : dgOf S.t ν S.B (table rid) parts (n + 1) = r₀.name := by
      rw [dg_mark (c := 0) (by rw [P.rid', c0]; rfl), nm, s.2, zero_add]; rfl
    refine ⟨fun x m => ?_, tr, g.rosters, fun e m => ?_, fun i a => ?_, fun x m => ?_, wire.1, wire.2.1, wire.2.2, by simp [Hosts.saw, g.wire.2.2.2]⟩
    · simp only [Hosts.saw, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · simpa only [keyIn, T'.rho s.1 (by omega), T'.lst s.1 (by omega)] using P.known.2.1
      · simpa only [imageIn, T'.rho s.1 (by omega), T'.lst s.1 (by omega)] using P.known.2.2.1
      · exact ins x m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, fun _ => lj⟩, ⟨(g.disk e m).1, old (g.disk e m).2⟩]
    · by_cases e' : i = j
      · subst e'; exact ⟨List.mem_cons_self, (i, _, _, _), by rw [e4]; exact List.mem_cons_self, rfl⟩
      · obtain ⟨b, x, c, c'⟩ := g.full i fun b => lvl_other e' ▸ a b
        exact ⟨List.mem_cons_of_mem _ b, x, e4 ▸ List.mem_cons_of_mem _ c, c'⟩
    · rw [e4] at m; rcases List.mem_cons.1 m with rfl | m
      exacts [⟨nd, rfl⟩, g.recs x m]
  · rw [if_neg (mt (P.sto n).1 s), List.nil_append] at e4
    rw [Held.replied, if_neg (by simp [sto, s])]
    simp only [hτ']
    refine ⟨ins, tr, g.rosters, fun e m => ⟨(g.disk e m).1, old (g.disk e m).2⟩, fun i a => e4 ▸ g.full i fun b => ?_, e4 ▸ g.recs,
      wire.1, wire.2.1, wire.2.2, by simp [g.wire.2.2.2]⟩
    have := a b; by_cases e' : i = j
    · subst e'; rw [lvl_self] at this; rw [lvl_out hj]; by_contra v; exact s ⟨b, by omega⟩
    · rwa [lvl_other e'] at this
theorem here_all (P : Passes L tab ν parts f cl c mk r₀ K) (H : Here L tab ν ct parts f cl c mk r₀ K pk len 0 ∅) :
    Here L tab ν ct parts f cl c mk r₀ K pk len (passAt S.t + S.N) ∅ :=
  all_rounds (fun _ u _ _ hj => here_step P u hj) (fun n _ ⟨d, w, z, r, m, g, rp⟩ => ⟨d, w, z, r, m.next, ⟨g.seen, fun j => lvl_next n j ▸ g.traces j, g.rosters,
    fun e a => lvl_next n e.1 ▸ g.disk e a, fun j => lvl_next n j ▸ g.full j, g.recs, g.wire⟩, rp⟩) H _ le_rfl
omit L in
theorem mid_start {h} {L : Low2 Below S.g h} (ok : S.Ok) {w : Wires Tri} {m : Below} {z : World Tri} {s : State Tri} {l : Sit → Link Tri}
    (cm : L.core m = ({ z with runs := z.runs ++ seats.map (begun S.t) }, s)) (fr : ∀ j : Sit, Fresh' S.t parts (z.runs.length + j) j (l j))
    (mt : Mates (fun j => (l j).nonce) ct parts f S { w with links := w.links ++ seats.map l }) (tables : z.tables = []) (passed : z.committed = S.before)
    (len : S.len = z.runs.length + 3) (tasks : ∀ a ∈ z.runs, a.transcript.task = .keygen 0) (recs : S.Recs s) (met : s.attemptsSpent = 0) :
    Mid (fun j => (l j).nonce) ct parts f (fun j => w.links.length + j) L 0 ∅ { w with links := w.links ++ seats.map l } m := by
  have l3 := ok.long
  have b0 (j) : S.B 0 j = {} ∧ ∃ k, S.p 0 j = .send {} k ∧ (S.t.plan.party S.t j).cont = some k := by
    obtain ⟨m, k, a, -, b, -⟩ := ok.early 0 (by omega) j
    obtain ⟨k', e⟩ := Witness.member_first S.t j
    rw [ok.first, e] at a; cases a
    exact ⟨(b ⟨0, 0, 0⟩ ⟨by omega, by omega⟩).symm, _, (ok.first j).trans e, by rw [e]; rfl⟩
  refine ⟨mt, cm ▸ ⟨tables, .inl passed, by simp [len, seats_length], fun a m => ?_, recs, met, fun c a m t ne => ?_⟩, fun j => .inl (z.runs.length + j),
    fun i j e => by simpa [Fin.ext_iff] using e, fun j => ⟨?_, l j, at_seat _ _ j, ?_⟩⟩
  · rcases List.mem_append.1 m with m | m
    · exact .inl (tasks a m)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact .inr rfl
  · rcases lt_or_ge c z.runs.length with u | u
    · exact (ne (t.symm.trans (tasks a (List.mem_of_getElem? ((List.getElem?_append_left u).symm.trans m))))).elim
    · rw [Option.mem_def, List.getElem?_append_right u, List.getElem?_map, Option.map_eq_some_iff] at m
      obtain ⟨j, m, rfl⟩ := m
      obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 m
      exact ⟨by simp [begun, seats, len]; omega, ⟨nofun, nofun⟩, by show 1 = min 1 _; omega, nofun⟩
  · obtain ⟨e, k, a, b⟩ := b0 j
    exact ⟨by simp [lvl]; omega, begun S.t j, cm ▸ at_seat _ _ j, rfl, rfl, rfl, by simp [lvl], by simp [lvl], rfl, _, k, a, b,
      congrArg (fun y : Message Tri => some (({} : Outgoing Tri (PartyState Tri)), y)) e.symm⟩
  · obtain ⟨a1, a2, a3, a4, -, a6, a7, a8, a9, a10, -, sh, a12⟩ := fr j
    exact ⟨⟨a1, a2, a3, a6, a7, a8, rfl, by simp [lvl], sh⟩, a4, fun _ => ⟨a10, a9.trans (b0 j).1.symm⟩, fun t => (a12 t).1, fun _ u => by simp [lvl] at u⟩
end MoulinHelped.ByteMove.Run.Sign
