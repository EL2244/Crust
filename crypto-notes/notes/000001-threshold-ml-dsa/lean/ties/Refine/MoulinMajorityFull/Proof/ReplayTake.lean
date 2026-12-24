import Refine.MoulinMajorityFull.Proof.ReplayChron
open Moulin MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits gots csOf' psOf handOf handedAt)
variable {G : Setup} {α β : Type} {X : Tables} {l l' : Link G} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {H : Here G} {j : Party G}

def oneV (X : Tables) (t : MoulinMajority.Task G) (key : Bytes) (a b : Party G) (u : Use) (q : Bool) : MoulinMajority.Stream :=
  ((bareLink t 0 a).streamId a b u q).input.elim 0 fun y => X.gOf y.1 (key :: y.2)
def arcV (X : Tables) (t : MoulinMajority.Task G) (key : Bytes) (a b : Party G) : PairStreams := fun u n =>
  (((oneV X t key a b u false).draw Moulin.P n : Fp), ((oneV X t key a b u true).draw q n : Fq))
def ditherV (X : Tables) (t : MoulinMajority.Task G) (rid nu : Bytes) (j : Party G) (x : Bytes × ℕ) : Pair :=
  ditherOf t.roundingRow (nth fun n : Fin 8 => X.gOf "dither" (x.1 :: [rid, nu, le 2 (t.number j), le 2 x.2] ++ [le 2 n]))
theorem uses_getD {γ : Type} [Zero γ] (v : Use → γ) (u : Use) : (uses.map v).getD (uses.idxOf u) 0 = v u := by
  have idx : uses.idxOf u < uses.length := List.idxOf_lt_length_of_mem (by simp [uses])
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem idx, List.getElem_idxOf, Option.map_some, Option.getD_some]
theorem draw_zero (m k : ℕ) : Stream.draw 0 m k = 0 := by
  have z (a n) : integer (Stream.read 0 a n) = 0 := by
    have : ∀ L : List ℕ, integer (L.map fun i => nth (0 : MoulinMajority.Stream) (a + i)) = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons x L ih =>
        have : nth (0 : MoulinMajority.Stream) (a + x) = 0 := by unfold nth; split <;> rfl
        rw [List.map_cons, this]; exact (congrArg (0 + 256 * ·) ih :)
    exact this _
  rw [draw_getD, Stream.kept_eq_in']
  generalize 2 ^ 22 + 1024 = N
  have all : ∀ y ∈ Stream.keptIn' 0 m 0 N, y.1 = 0 := fun y hy => by
    simp only [Stream.keptIn', z, Nat.zero_mod, List.mem_filter, List.mem_map] at hy
    obtain ⟨⟨i, -, rfl⟩, -⟩ := hy; rfl
  generalize Stream.keptIn' 0 m 0 N = L at all
  rw [List.getD_eq_getElem?_getD]
  rcases e : L[k]? with _ | y
  exacts [rfl, all y (List.mem_of_getElem? e)]
theorem computes_arc (o a b : Party G) : ∃ v, Computes X (H.arc o a b) v ∧
    (o ∈ H.l.task.partners H.l.party → ∀ u ≠ Use.online, v u = arcV X H.l.task (H.runs o) a b u) := by
  have one (u : Use) (q : Bool) : ∃ v : MoulinMajority.Drawn, Computes X (if u = .online then
      drawnOf q <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part a, H.l.task.part b] ++ [le 8 (modulus q)])
      else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId a b u q).input with
        | some y => drawnOf q <$> gAt y.1 (H.runs o :: y.2) | none => pure 0 else pure 0) v ∧
      (o ∈ H.l.task.partners H.l.party → u ≠ .online → ∀ n, v n = (oneV X H.l.task (H.runs o) a b u q).draw (modulus q) n) := by
    split_ifs with c d
    · exact ⟨_, (computes_prf _ _ _).map _, fun _ e => (e c).elim⟩
    · unfold oneV
      rw [show (bareLink H.l.task 0 a).streamId a b u q = H.l.streamId a b u q from rfl]
      rcases (H.l.streamId a b u q).input with _ | y
      · exact ⟨_, computes_pure _, fun _ _ _ => (draw_zero _ _).symm⟩
      · exact ⟨_, (computes_g _ _).map _, fun _ _ _ => rfl⟩
    · exact ⟨_, computes_pure _, fun e => (d e).elim⟩
  choose v v1 v2 using one
  refine ⟨_, (computes_mapM _ fun u _ => ((v1 u false).map _).seq (v1 u true)).bind (computes_pure _), fun e u hu => ?_⟩
  rw [uses_getD]
  funext n
  rw [arcV, v2 u false e hu, v2 u true e hu]; rfl

def bares (ps : List ((MoulinMajority.Field G × Party G) × Bytes)) : List ((MoulinMajority.Field G × Party G) × Bytes) := ps.filter fun y => !(y.1.1 matches .echo ..)
def bareAt (e : Road.Flown G) (j : Party G) : Bytes :=
  (bares ((({ e.1 with party := j } : Link G).cut e.2.2.1.common (e.2.2.1.own j)).getD ⟨[], []⟩).ps).flatMap (·.2)
theorem bareAt_eq {e : Road.Flown G} (hb : Batch e.1.task) {w g} (hm : Fitted e.1 e.2.1) (w1 : WordFits e.1 w)
    (w2 : e.2.2.1 = ByteBlame.formReply e.1 e.2.1 w g) (j : Party G) : bareAt e j = bareOwn e.1 e.2.1 g j := by
  have cut := Road.cut_formed (given := g) (l' := { e.1 with party := j }) hb hm w1 rfl rfl
  rw [bareAt, w2]; erw [cut]
  rw [Option.getD_some, bares, psOf, List.filter_flatMap, List.flatMap_assoc, bareOwn]
  refine List.flatMap_congr fun ⟨f, n⟩ _ => ?_
  cases f <;> simp [List.filter_map, Function.comp_def, List.flatMap_map]
theorem cutAt_bare {e : Road.Flown G} (hb : Batch e.1.task) {w g} (hm : Fitted e.1 e.2.1) (w1 : WordFits e.1 w)
    (w2 : e.2.2.1 = ByteBlame.formReply e.1 e.2.1 w g) (ht : l.task = e.1.task) (hF : l.fields = e.1.fields) :
    cutAt true l e.2.2.1.common (bareAt e l.party) = some ⟨(cutCommon e.1 e.2.2.1.common).cs, bares (psOf e.1 e.2.1 g l.party)⟩ ∧
      l.cut e.2.2.1.common (e.2.2.1.own l.party) = some ⟨(cutCommon e.1 e.2.2.1.common).cs, psOf e.1 e.2.1 g l.party⟩ := by
  have cut := Road.cut_formed (given := g) hb hm w1 ht hF
  have cut' := Road.cut_formed (given := g) (l' := { e.1 with party := l.party }) hb hm w1 rfl rfl
  have bo : bareAt e l.party = ((bares (psOf e.1 e.2.1 g l.party)).map (·.2)).flatten := by
    rw [bareAt, w2]; erw [cut']; rw [Option.getD_some, List.flatMap_def]
  rw [bo, w2, cut_common hb hm w1]
  refine ⟨?_, cut⟩
  have keys : ((l.fields.filter fun f => !(f matches .echo ..)).flatMap fun f => (f.sources l.task l.party).map (f, ·)) =
      (bares (psOf e.1 e.2.1 g l.party)).map (·.1) := by
    have := congrArg (List.filter fun y : MoulinMajority.Field G × Party G => !(y.1 matches .echo ..)) (Road.ps_keys (l := e.1) (m := e.2.1) (given := g) (j := l.party))
    rw [List.filter_map] at this
    rw [ht, hF]
    refine .trans ?_ this
    generalize e.1.fields = L
    induction L with
    | nil => rfl
    | cons f L ih => rw [List.flatMap_cons, List.filter_append, ← ih, List.filter_cons]; cases f <;> simp [List.filter_map, Function.comp_def]
  obtain ⟨c, d⟩ := Road.cut_zip _ (fun x : MoulinMajority.Field G × Party G => x.1.pieceAt e.1.task x.2) id
    (fun y m => Road.ps_fit (j := l.party) (given := g) hb hm y (List.mem_of_mem_filter m) : ∀ y ∈ bares (psOf e.1 e.2.1 g l.party), _)
  unfold Link.cut at cut
  simp only [cutAt, if_true]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Cut.mk.injEq] at cut ⊢
  obtain ⟨a, a1, -, -, a2, -⟩ := cut
  refine ⟨a, a1, (bares (psOf e.1 e.2.1 g l.party)).map (·.2), ?_, a2, ?_⟩
  · erw [keys]; rw [ht]; exact c
  · erw [keys]; simpa using d

structure Holds (X : Tables) (t : MoulinMajority.Task G) (j : Party G) (nonce : Bytes) (seeds : List Bytes) (runs : Party G → Bytes) (h : ByteBlame.RoundLog G)
    (l : Link G) (H : Here G) : Prop where
  (t' : H.l.task = t) (party : H.l.party = j) (parts : H.l.parts = l.parts) (nonce' : H.l.nonce = nonce) (n : H.l.n = l.n) (sid : H.l.sid = l.sid)
  (dg : H.l.digest = l.digest) (nu : H.l.ditherSalt = l.ditherSalt) (audited : H.l.audited = l.audited) (attempts : H.l.attempts = 0) (bare : H.bare = true)
  (seeds' : H.seeds = seeds) (runs' : H.runs = runs) (picks : H.l.picks = [])
  named : h ≠ [] → ∀ a ∈ t.partners j, ∀ u ≠ Use.online, (H.own.streams a).1 u = arcV X t (runs a) j a u ∧ (H.own.streams a).2 u = arcV X t (runs a) a j u
  received : H.received = handedAt t h j
  dither : 2 ≤ h.length → H.dither = fun c => (seeds.zipIdx.map (ditherV X t l.sid l.ditherSalt j)).getD c 0
theorem computes_lift {p : Prg α} {a} (u : Computes X p a) {f : α → Run G β} {y} (v : Computes X ((f a).run H) y) :
    Computes X ((lift p >>= f).run H) y := (u.bind (f := fun a => pure (a, H)) (computes_pure _)).bind v
theorem computes_if {c : Prop} [Decidable c] {p q : Prg α} {a a'} (u : Computes X p a) (v : Computes X q a') :
    Computes X (if c then p else q) (if c then a else a') := by split_ifs <;> assumption
theorem computes_need {c : Prop} [Decidable c] (u : c) : Computes X (need c) () := by rw [need, if_pos u]; exact computes_pure _
theorem partners_sub (hb : Batch t) {a} (u : a ∈ t.partners j) : a ∈ (t.partyList ++ t.receiverList).erase j := by
  have nd : t.partyList.Nodup := sort_nodup ..
  unfold Task.partners at u
  split_ifs at u
  · exact u
  · rw [hb.news, List.append_nil]; exact (List.Sublist.erase j (by obtain ⟨S, key, K, rfl⟩ := hb.form; exact List.take_sublist ..)).subset u
end Refine.MoulinMajorityFull.Coordinator.Again
