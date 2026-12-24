import Rime.Counted.Proof.Bytes.Stub
import Rime.Counted.Proof.Sums.Offer
open Cost Rime.Masked
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {ρ : Row} {x : Caps} {θ : Ghost x} {φ : Fees}

theorem within {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r} (h : _root_.Cost.Ex E δ J v p r c m) (e : m ≤ n) : _root_.Cost.Ex E δ J v p r c n :=
  h.mono (fun _ _ => id) e
theorem ret {Q : Type} {R : Q → Type} {J : Port Q R} {y : α} {r} (h : Ev E v y r c m) : _root_.Cost.Ex E δ J v (pure y) r c m := Ex.pure
theorem toDig_code {y : Bytes} (h : y.length = 64) : code (Share.toDig y) = code y :=
  congrArg (code : Bytes → Val) (List.ext_getElem (by simp [h]) fun i _ _ => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem ..)
instance evToDig {y : Bytes} [h : Ev E v y (len 64) c m] : Ev E v (Share.toDig y) (sized 514) c m :=
  h.as fun _ p => ⟨p.1.trans (toDig_code p.2).symm, (Steering.len_sized p).2⟩
instance {W} {l : List (Share.Entry ρ W)} {y p s} : Keeps Entry.ct l n ⟨(l.getD n y).ct, p, s⟩ :=
  ⟨fun z e => by rw [List.getD_eq_getElem?_getD, Option.mem_def.1 e]; rfl⟩
theorem readOr [Data α] {f : α → β} {i z r} (h : Ev E v f (table (withDefault z r)) c m) (h' : Ev E v i (sized b) c' m') (h'' : Ev E v z r c'' m'') :
    Ev E v (f i) r (onSome (ap .get c c') c'' .snd) (m + m' + 1 + 2 * b + 1 + max m'' 1 + 11) :=
  have : Source v f := ⟨⟩; Ev.want
instance (priority := 1300) evPad [Fact (ρ ∈ Rime.rows)] {W} {y : Share.Entry ρ W} {i} [h : Ev E v y.pads (table (withDefault 0 wraps)) c m]
    [h' : Ev E v i (sized b) c' m'] : Ev E v (y.pads i) wraps (onSome (ap .get c c') (zeroWraps_made ρ).code .snd)
      (m + m' + 1 + 2 * b + 1 + max 170000 1 + 11) := readOr h h' evZeroWraps
theorem find_made : Made 100 fun c => ∀ (x : Caps) E j (y : List (Share.Entry x.ρ x.W) × Dig) w, both (entries j) (sized 514) y w →
    Ev E w (y.1.findIdx (·.ct = y.2)) (ctr j) c 1100 := by
  apply Exists.intro; refine ⟨fun x E j y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    rw [find_eq]
    exact (Ev.want (r := ctr j)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evFind {s : Above x.ρ x.W} {y} [h : Ev E v (s.entries, y) (both (entries j) (sized 514)) c m] :
    Ev E v (s.find y) (ctr j) (.comp find_made.code c) (m + 1100 + 1) := h.comp (find_made.spec x E j (s.entries, y))

abbrev Shown (x : Caps) := Stage x × Tok x.ρ × Session x.ρ x.W × Dig × Bytes
abbrev shows (b : ℕ) (a : Val) (j : ℕ) : _root_.Cost.Rep (Shown x) := both (stage a j) (both tok (both Counted.content (both (sized 514) (sized b))))
def opened (s : Above x.ρ x.W) (y : Session x.ρ x.W) : U x.ρ x.W (List (Share.Entry x.ρ x.W)) :=
  if s.find y.ssid < s.entries.length then pure s.entries else Share.box (.start y.S (Share.toDig y.mu)) >>= fun _ => pure (s.entries ++ [fresh y.ssid])
theorem opened_made (x : Caps) : Made 600 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ θ φ a j [Fact (j < 2 ^ 290)] (y : _ × _) w,
    both (above a j) Counted.content y w → _root_.Cost.Ex E δ (beneath θ φ) w (opened (x := x) y.1 y.2) (entries (j + 1)) c (6000 + φ.op) := by
  apply Exists.intro; refine ⟨fun E δ θ φ a j _ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    unfold opened
    apply within
    · apply branch
      · infer_instance
      · exact ret (Ev.into inferInstance)
      · apply next inferInstance; intro _; exact ret (Ev.into inferInstance)
    · omega
  · exact Sized.out.trans (by decide +kernel)
def pads (x : Caps) (y : Dig × Fin x.ρ.n × Session x.ρ x.W × Share.Entry x.ρ x.W) : U x.ρ x.W (Fin x.ρ.n → Masked.Wraps x.ρ) :=
  each x.ρ.n fun j => if j ∈ y.2.2.1.S.1.erase y.2.1 then
    (if j ∈ x.W.C then Share.side (.pad y.1 j (y.2.2.1.commits j)) else pure (y.2.2.2.pads j)) else pure 0
theorem pads_made (x : Caps) : Made 1500 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ θ φ y w, y.2.1 ∈ y.2.2.1.S.1 →
    both (sized 514) (both (sized 4) (both Counted.content entry)) y w →
    _root_.Cost.Ex E δ (beneath θ φ) w (pads x y) (table wraps) c (1700000 + (x.ρ.t - 1) * φ.big) := by
  apply Exists.intro; refine ⟨fun E δ θ φ y w i h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have e : #(y.2.2.1.S.1.erase y.2.1) = x.ρ.t - 1 := by rw [card_erase_of_mem i, y.2.2.1.S.2]
    obtain ⟨h1, -, h2, -⟩ := row_facts _ ‹Fact (x.ρ ∈ Rime.rows)›.out
    refine (Signing.Ex.members (m' := 170200 + φ.big) upParties (fun _ => inferInstance) (fun _ => (branch inferInstance inferInstance
      (Ex.pure (h := Ev.into inferInstance))).mono (fun _ _ => id) (by simp only [show Nat.size 5 = 3 by decide]; omega)) fun _ => inferInstance).mono (fun _ _ => id) ?_
    rw [e, mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem code_wraps [H : Fact (ρ ∈ Rime.rows)] (y : Fin ρ.K → High) : code (fun j => ((y j).wrap : Wrap 1)) = code y := by
  rw [code_listed, code_listed]; simp only [code_wrap H.out]
def written (y : Stage x) (l : List (Share.Entry x.ρ x.W)) (n : ℕ) (ct : Dig) (sd : Seed) (r : Dig × Masked.Wraps x.ρ) : Above x.ρ x.W :=
  ⟨y.2.2.2.1.rho, y.2.2.2.1.A, y.2.2.2.1.ks, y.2.2.2.1.img, y.2.2.2.1.keys, y.2.2.2.1.group, y.2.2.2.1.links, y.2.2.2.1.log,
    update y.2.2.2.1.cells ((y.1.gid, y.2.1), sd) (some r),
    l.set n ⟨(l.getD n (fresh ct)).ct, update (l.getD n (fresh ct)).pads y.2.1 r.2, (l.getD n (fresh ct)).sent⟩⟩
theorem written_made (x : Caps) : Made 18000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E a j [Fact (j < 2 ^ 290)]
    (y : Stage x × List (Share.Entry x.ρ x.W) × ℕ × Dig × Seed × Dig × Masked.Wraps x.ρ) w, y.1.2.2.2.1.group = some y.1.1 →
    both (stage a j) (both (entries (j + 1)) (both cnt (both (sized 514) (both (sized 386) exact)))) y w →
    Ev E w (written y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (above a (j + 1)) c 759600000 := by
  apply Exists.intro; refine ⟨fun E a j _ y w e h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have h1 : Ev E w (top y.1.2.2.2.1.group y.1.2.2.2.1.cells) (front a j) _ _ := inferInstance
    have h2 := Ev.on (inferInstance : Ev E w y.2.2.2.2.2 exact _ _) ((pack_made x).spec E Fact.out y.1.1.gid y.1.2.1 y.2.2.2.2.1 y.2.2.2.2.2)
    have h3 : Ev E w (top y.1.2.2.2.1.group (update y.1.2.2.2.1.cells ((y.1.1.gid, y.1.2.1), y.2.2.2.2.1) (some y.2.2.2.2.2))) (front a (j + 1)) _ _ :=
      h1.via ((Ev.wantCode (e := (y.1.2.1, y.2.2.2.2.1))).two h2) (k := 7501000) fun _ _ p ⟨_, _, e', q, q'⟩ => by
        rw [e', q.1, e]; exact front_put (by rw [← e]; exact p) q'
    have h4 : Ev E w y.2.2.2.2.2 (both (sized 514) wraps) _ _ := (inferInstance : Ev E w y.2.2.2.2.2 exact _ _).as fun _ p =>
      p ▸ ⟨⟨rfl, Small.out _⟩, rfl, Small.out _⟩
    exact (Ev.into (by unfold written; infer_instance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def answered (y : Shown x) (l : List (Share.Entry x.ρ x.W)) (n : ℕ) (hv : Fin x.ρ.K → High) (sd : Seed) : Done x Seed :=
  ((some sd, ⟨y.1.2.2.2.2.2.offer, some ((y.2.2.2.1, y.2.1), some y.2.2.1)⟩, [.bind y.2.2.1.S y.2.2.1.ssid y.2.2.2.2]),
    written y.1 l n y.2.2.1.ssid sd (y.2.1.cm, y.2.1.sw - fun j => (hv j).wrap))
theorem answered_made (x : Caps) : Made 19500 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E b a j [Fact (j < 2 ^ 290)]
    (y : Shown x × List (Share.Entry x.ρ x.W) × ℕ × (Fin x.ρ.K → High) × Seed) w, y.1.1.2.2.2.1.group = some y.1.1.1 →
    both (shows b a j) (both (entries (j + 1)) (both cnt (both exact (sized 386)))) y w →
    Ev E w (answered y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (done (b + 528) a j) c 913600000 := by
  apply Exists.intro; refine ⟨fun E b a j _ y w e h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have h1 : Ev E w (fun j => ((y.2.2.2.1 j).wrap : Wrap 1)) exact _ _ :=
      (inferInstance : Ev E w y.2.2.2.1 exact _ _).as fun _ p => p.trans (code_wraps _).symm
    have h2 := Ev.codes (inferInstance : Ev E w y.1.2.1.cm _ _ _) (evSubWraps (h := (inferInstance : Ev E w y.1.2.1.sw _ _ _)) (h' := h1))
    have h3 := (bothOf (inferInstance : Ev E w y.1.1 _ _ _) (bothOf (inferInstance : Ev E w y.2.1 _ _ _) (bothOf (inferInstance : Ev E w y.2.2.1 _ _ _)
      (bothOf (inferInstance : Ev E w y.1.2.2.1.ssid _ _ _) (bothOf (inferInstance : Ev E w y.2.2.2.2 _ _ _) h2))))).comp fun u =>
        (written_made x).spec E a j _ u e
    have : Le (6 + (514 + b + 1) + 1 + 6) (b + 528) := ⟨by omega⟩
    exact (bothOf (Ev.into inferInstance) h3).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def dropped (y : Stage x) (l : List (Share.Entry x.ρ x.W)) : Done x α := ((none, ⟨y.2.2.2.2.2.offer, none⟩, []),
  ⟨y.2.2.2.1.rho, y.2.2.2.1.A, y.2.2.2.1.ks, y.2.2.2.1.img, y.2.2.2.1.keys, y.2.2.2.1.group, y.2.2.2.1.links, y.2.2.2.1.log, y.2.2.2.1.cells, l⟩)
def bindWith (y : Shown x) (l : List (Share.Entry x.ρ x.W)) (n : ℕ) : U x.ρ x.W (Done x Seed) :=
  pads x (y.1.1.gid, y.1.2.1, y.2.2.1, l.getD n (fresh y.2.2.1.ssid)) >>= fun pad =>
    Share.box (.bind n y.1.2.1 (y.2.2.1.sum - ∑ j, pad j - y.2.1.sw)) >>= fun r => r.elim (pure (dropped y.1 l)) fun hv =>
      sample (unif Seed) >>= fun sd => pure (answered y l n hv sd)
theorem bindWith_made (x : Caps) : Made 25000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Flips E] δ θ φ b a j [Fact (j < 2 ^ 290)]
    (y : Shown x × List (Share.Entry x.ρ x.W) × ℕ) w, y.1.1.2.2.2.1.group = some y.1.1.1 → y.1.1.2.1 ∈ y.1.2.2.1.S.1 →
    both (shows b a j) (both (entries (j + 1)) cnt) y w → _root_.Cost.Ex E δ (beneath θ φ) w (bindWith y.1 y.2.1 y.2.2) (done (b + 528) a j) c
      (1848700000 + (x.ρ.t - 1) * φ.big + φ.req) := by
  apply Exists.intro; refine ⟨fun E _ δ θ φ b a j _ y w e i h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩; have : Le 1 (b + 528) := ⟨by omega⟩
    unfold bindWith
    apply within
    · apply next (Ex.from inferInstance fun u => (pads_made x).spec E δ θ φ _ u i); intro pad
      apply next inferInstance; intro r
      apply orNone (ev_snd r.ok) (ret (Ev.into (by unfold dropped; infer_instance))); intro hv
      apply next (seed_ex _); intro sd
      exact ret (Ev.comp (e := (y.1, y.2.1, y.2.2, hv.a, sd.a)) inferInstance fun u => (answered_made x).spec E b a j (y.1, y.2.1, y.2.2, hv.a, sd.a) u e)
    · simp only [show Nat.size 5 = 3 by decide, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
