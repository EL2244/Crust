import MoulinHelped.Proof.Approvals.Plan
import MoulinHelped.Witness.OnBytes.Kit
import MoulinHelped.Witness.Runs.LateLock
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Approvals (Path Does hashOf keyOf)
open MoulinHelped.Linking (passAt)
def five5 : Setup := ⟨5, 64, 4, 4, 4, 64, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
abbrev Tri : Setup := five5
abbrev Sit := Party Tri
theorem tri_on_zero : Tri.members 0 = univ := by ext j; simp [Setup.members, Tri, five5]
theorem card_sit : #(univ : Finset Sit) = 5 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
theorem tri_ok : Tri.Ok := by
  refine ⟨fun j => ⟨by simp [Tri, five5], by have := j.2; simp only [Tri, five5] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · show #(Tri.members ρ ∩ ∅) ≤ _; rw [Finset.inter_empty, Finset.card_empty]; exact Nat.zero_le _
  · by_cases h : ρ = 0
    · subst h; right; rw [tri_on_zero, card_sit]; exact ⟨⟨le_rfl, by decide⟩, by decide, rfl⟩
    · left; exact Finset.eq_empty_of_forall_notMem fun j hj => h (Finset.mem_filter.1 hj).2.symm

def kit : Kit Tri := ⟨Wit.plainKem, id, 20⟩
def zeros (n : ℕ) : Bytes := .replicate n 0

variable (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes)
def sumSet : Finset Sit := if t.slots = 0 then t.dealers.toFinset else t.parties
def commonOf : Bytes := F.flatMap fun
  | .nonces => (t.partyList ++ t.receiverList).flatMap ν | .sum _ f => pack f (∑ j ∈ sumSet t, (b j).sum)
  | .word n => zeros n | .image n => pack [(true, n)] 0 | .clear n => pack [(false, n)] 0
  | f@(.list _) | f@(.echo ..) => (f.senders t).flatMap fun j => pack (f.entry t j) ((b j).entry j) | _ => []
def privateOf (i : Sit) : Bytes := F.flatMap fun f => (f.sources t i).flatMap fun j => match f with
  | .ciphertexts .. => ct j i | .deal d => pack (dealForm t d) ((b j).deal d i) | .echo .. => zeros 32
  | .batched .. => pack (f.piece t).1 ((b j).entry i) ++ zeros 32 | .packed _ => pack (f.pieceAt t j).1 0 | _ => []
def listed (j : Sit) : Option (Field Tri) := F.find? fun f => (f matches .list _ ∨ f matches .echo ..) ∧ j ∈ f.senders t
def sumOf : Vals := (F.findSome? fun | .sum _ f => some (cut (Form.span f) (∑ j ∈ sumSet t, (b j).sum)) | _ => none).getD 0
def listOf (j : Sit) : Vals := (listed t F j).elim 0 fun f => cut (Form.span (f.entry t j)) ((b j).entry j)
def handOf (i : Sit) (d : Bool) (j : Sit) : Vals := if j = i then (b i).entry i else
  (F.find? fun f => j ∈ f.sources t i ∧ (f matches .batched .. ∨ f = .deal d)).elim 0 fun f =>
    cut (Form.span (f.piece t).1) (if f = .deal d then (b j).deal d i else (b j).entry i)
def Fits (r : Broadcast Tri) : Prop := r.sum = sumOf t F b ∧ r.list = listOf t F b ∧ r.audited = range t.attempts ∧
  (r.rows = fun _ _ => false) ∧ r.word = 0
def heard (rid : Bytes) (first : Option (Sit → ℕ)) : Broadcast Tri where
  sum := sumOf t F b
  list := listOf t F b
  nonces j := first.elim (.inr (integer ((listed t F j).elim [] fun f => pack (f.entry t j) ((b j).entry j)))) fun f => .inl (f j)
  sid n := rid.getD n 0
  audited := range t.attempts
  aux := (commonOf t F b ν).map (·.val)

variable (g : Oracles) (T : Table Tri) (δ : Sit → ℕ → Pair) (B : ℕ → Sit → Message Tri)
def at' (n : ℕ) : List (Field Tri) := t.rounds.getD n []
def ownOf (j : Sit) : PartyState Tri := ⟨fun i => (T j i, T i j), handOf t (at' t 1) (B 1) j, δ j⟩
def Has (n : ℕ) (j : Sit) (o : PartyState Tri) : Prop := (1 ≤ n → o.streams = (ownOf t T δ B j).streams) ∧ (2 ≤ n → o = ownOf t T δ B j)
def Tested {O : Type} (m : Outgoing Tri O) (e : Finset Sit) (n : ℕ) (j : Sit) (got : Sit → Vals) : Prop :=
  m.echo = e ∧ (m.lists → got j = (B n j).entry j) ∧ ∀ i ∈ e, (B n i).entry j = got i
def Plain : Prop := (∀ j, T j j = 0) ∧ ∀ i j n k, (T i j (.opening n) k).2 = 0
def Early' (κ : Sit → PrepResult Tri) : Prop := Plain T ∧
  (∀ j, if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ j ∈ (nth <$> each 64 fun _ => dither t.roundingRow).support else δ j = 0) ∧
  ∃ (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (e : ℕ → Finset Sit), (∀ j, p 0 j = t.plan.party t j) ∧ (∀ j, p (passAt t) j = .done (κ j)) ∧
    ∀ n < passAt t, ∀ j, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has t T δ B n j o → m.body o = B n j) ∧
      Tested B m (e n) n j (listOf t (at' t n) (B n)) ∧ ∀ r, Fits t (at' t n) (B n) r → k r r.list = p (n + 1) j
def Late' (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) (N : ℕ) (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) : Prop :=
  (∀ j, servedLog g (q₀ j) = (A 0 j, q 0 j)) ∧ ∃ e : ℕ → Finset Sit, ∀ n < N, ∀ j, let n' := passAt t + n
    ∃ m k, q n j = .send m k ∧ m.body (own j) = B n' j ∧
      let got := if m.spread then handOf t (at' t n') (B n') j false else listOf t (at' t n') (B n')
      Tested B m (e n) n' j got ∧ ∀ r, Fits t (at' t n') (B n') r → servedLog g (k r got) = (A (n + 1) j, q (n + 1) j)
def stores (l : List Ask) : List (KeyInfo × (OutputShares → Vals)) := l.filterMap fun | .store key sh => some (key, sh) | _ => none
def outOf (κ : Sit → PrepResult Tri) (j : Sit) : OutputShares :=
  (κ j).out j (ownOf t T δ B j) + Pi.single .pad (padOver j t.parties (ownOf t T δ B j).streams .online)
def KeyRun (rid : Dig) (wd : Sit → Vals) (key : KeyInfo) (v : Sit → Vals) : Prop := ∃ κ A q, let t : Task Tri := .keygen 0
  let own (j : Sit) := outOf t T 0 B κ j + Pi.single .wideMask (wd j)
  Early' t T 0 B κ ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧ key.committee = 0 ∧
  Late' t g B own (fun j => (fun _ => none) <$> keygenFinish t j rid 0 0) 8 A q ∧ ∀ j, (∀ n < 8, stores (A n j) = []) ∧
    (∃ sh, stores (A 8 j) = [(key, sh)] ∧ sh (own j) = v j) ∧ ∃ m k, q 8 j = .send m k ∧ m.body (own j) = B 31 j
def KeyValues : Prop := ∃ g T B rid wd key v, KeyRun g T B rid wd key v ∧
  ∀ (i j : Sit) (u : Use), u ≠ .online → 3 ≤ i.val → 3 ≤ j.val → T i j u = 0

def Nice (h : Bytes → Dig) (named : ℕ → Prop) : (x : SecretCall Tri) → x.Reply → Prop
  | .hash x, y => y = List.ofFn (h x) | .ask (.g w _), y => w = label "audit" → y = 0 | .nonce, y => y.length = 64
  | .seed, y | .run .., y => named y | .enc _, y => ∃ x ∈ y, x.1.length = 1568 | .tag .., y => y = zeros 32
  | .check _ _ τ, y => τ = zeros 32 → y = true | _, _ => True
structure Low (σ : Type) (o : Oracles) (h : Bytes → Dig) where
  (act : (x : Vault Tri) → σ → x.Reply → σ → Prop) (core : σ → GameState Tri) (room : σ → ℕ) (named : σ → ℕ → Prop) (picks : Prop)
  ora : ∀ x s, act (.ora x) s (o x) s
  count : ∀ s, act .count s (core s).1.runs.length s
  look : ∀ s, ∃ y, act .look s y s ∧ y.1.length = (core s).2.runs.length ∧ y.2 = Approvals.pubs (core s)
  start : ∀ j t s y z, Does o (.start j t) (core s) y z → ∃ s', act (.start j t) s y s' ∧ core s' = z ∧ room s' = room s ∧ named s ≤ named s'
  wave : ∀ e ts m s y z, Does o (.online (.sign e ts m)) (core s) y z →
    ∃ s', act (.sign e ts m) s y s' ∧ core s' = z ∧ room s' = room s ∧ named s ≤ named s'
  audit : ∀ l b s, ∃ y s', act (.audit l b) s y s' ∧ core s' = core s ∧ room s' = room s ∧ named s ≤ named s'
  owed : ∀ l s, ∃ y s', act (.owed l) s y s' ∧ core s' = core s ∧ room s' = room s ∧ named s ≤ named s'
  sec : ∀ x u s, (x matches .enc _ → 0 < room s) → ∃ y s', act (.sec x u) s y s' ∧ core s' = core s ∧
    room s ≤ room s' + (if x matches .enc _ then 1 else 0) ∧ named s ≤ named s' ∧ Nice h (named s') x y
  fresh : picks → ∀ s (old : List Bytes), old.length < 256 → ∃ y s', act (.sec .nonce) s y s' ∧ core s' = core s ∧ room s' = room s ∧ named s ≤ named s' ∧
    y.length = 64 ∧ y ∉ old
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} (L : Low σ o h)
def Low.Makes (x : ByteMove Tri) (z : Wires Tri × σ) (y : x.Reply) (z' : Wires Tri × σ) : Prop :=
  Approvals.Path L.act (z.1.answer kit x) z.2 (y, z'.1) z'.2
def Low.Keeps (n : ℕ) (s s' : σ) : Prop := L.room s ≤ L.room s' + n ∧ L.named s ≤ L.named s'
def Always (p : (σ : Type) → (o : Oracles) → (h : Bytes → Dig) → Low σ o h → Wires Tri → σ → Prop) : Prop := ∀ σ o h L w s, p σ o h L w s

def rosterOf (pk : Sit → Bytes) : Bytes := [3, 5, 72, 1] ++ (univ.sort (· ≤ ·)).flatMap pk ++ zeros 96
def Keys (pk : Sit → Bytes) : Prop := Injective pk ∧ ∀ j, (pk j).length = 1568
def Rosters : Prop := Always fun _ _ h L w s => Keys w.pk → w.committees = [] → w.barred = [] → let d := rosterOf w.pk
  ∃ s', L.Makes (.committee 0 d) (w, s) (some []) ({ w with committees := [(0, d, hashOf h "cohort" [d])] }, s') ∧ L.core s' = L.core s ∧ L.Keeps 0 s s'
def version : Bytes := text "moulin-h-1"
def keyTask (y : Bytes) : List Bytes := [version, [1], [0], y, counted [1, 2, 3, 4, 5], []]
def batchTask (y name x : Bytes) : List Bytes := [version, [2], [4], y, counted [1, 2, 3, 4, 5], name, counted [1, 2, 3], x]
def Names (o : Oracles) (h : Bytes → Dig) (w : Wires Tri) (j : Sit) (parts : List Bytes) (t : Task Tri) : Prop :=
  let d := rosterOf w.pk; let y := hashOf h "cohort" [d]
  Keys w.pk ∧ w.committees = [(0, d, y)] ∧ (parts = keyTask y ∧ t = .keygen 0 ∨ ∃ name key keys, name.length = 64 ∧ key.committee = 0 ∧
    w.stored.find? (·.1 = j) = some (j, name, key, keys) ∧ (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧
    parts = batchTask y name (Approvals.keyOf o h key.rho key.t) ∧ t = .batch univ key 4)
def Starts : Prop := Always fun _ o h L w s => ∀ j parts t b z, Names o h w j parts t → (t.attempts = 0 → 4 ≤ L.room s) →
  Does o (.start j t) (L.core s) (.sent b) z → ∃ y l s', let c := (L.core s).1.runs.length
    L.Makes (.start j (encode parts)) (w, s) (some y) ({ w with links := w.links ++ [l] }, s') ∧ L.core s' = z ∧ L.Keeps (if t.attempts = 0 then 4 else 0) s s' ∧
    l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.runBelow = .inl c ∧ l.first = c ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = b ∧ l.isOpen ∧
    l.nonce.length = 64 ∧ (L.picks → w.links.length < 256 → ∀ l' ∈ w.links, l'.nonce ≠ l.nonce) ∧ (t.attempts = 0 → ∀ i ≠ j, (l.sent i).1.length = 1568) ∧
    l.seeds.length = (if j ∈ t.rounders then t.candidates else 0) ∧ (∀ x ∈ l.seeds, L.named s' x) ∧ l.fast = false
variable (h) (parts : List Bytes)
def ridOf : Bytes := hashOf h "rid" (parts ++ (univ.sort (· ≤ ·)).map ν)
def dgOf : ℕ → Bytes | 0 => ridOf ν h parts | n + 1 => hashOf h "view" [dgOf n, commonOf t (at' t n) (B n) ν]
def Waits (j : Sit) (n : ℕ) (l : Link Tri) : Prop := l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.n = n ∧ l.attempts = 0 ∧ l.start = 0 ∧
  l.nonce = ν j ∧ (1 ≤ n → l.sid = ridOf ν h parts ∧ l.digest = dgOf t ν B h parts n ∧ l.apart = []) ∧ l.fast = false
def Replies : Prop := Always fun _ _ h L w s => ∀ (t : Task Tri) B ν ct parts (f : Sit → ℕ) c j n l (Q : Response Tri → GameState Tri → Prop),
  (t = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ t = .batch univ key 4) → n + 1 < t.rounds.length + t.attempts → (∀ i, (ν i).length = 64) →
  w.links[c]? = some l → Waits t ν B h parts j n l → l.isOpen → l.last = B n j →
  (n = 0 → ∀ i, ∃ l' ∈ w.links.find? fun x => x.party = i ∧ ν i = x.nonce, l'.first = f i ∧
    (t.attempts = 0 → l'.parts = parts ∧ (i ≠ j → (l'.sent j).1 = ct i j ∧ (ct i j).length = 1568))) →
  (∀ l' s₁, Waits t ν B h parts j (n + 1) l' → l'.runBelow = l.runBelow → l'.seeds = l.seeds → L.core s₁ = L.core s → ∃ said s₂,
    L.act (.step l' (heard t (at' t n) (B n) ν (ridOf ν h parts) (if n = 0 then some f else none)) ⟨fun _ => none, handOf t (at' t n) (B n) j, ∅⟩)
      s₁ said s₂ ∧ L.Keeps 0 s₁ s₂ ∧ Q said (L.core s₂)) →
  ∃ y w' s' said l', L.Makes (.reply c (commonOf t (at' t n) (B n) ν) (privateOf t (at' t n) (B n) ct j)) (w, s) (some y) (w', s') ∧
    L.Keeps 0 s s' ∧ Q said (L.core s') ∧ w'.pk = w.pk ∧ w'.committees = w.committees ∧ w'.links = w.links.set c l' ∧
    Waits t ν B h parts j (n + 1) l' ∧ l'.first = l.first ∧ l'.sent = l.sent ∧ l'.seeds = l.seeds ∧
    l'.runBelow = (if (L.core s).2.runs.length < (L.core s').2.runs.length then .inr (L.core s).2.runs.length else l.runBelow) ∧
    (∀ b, said = .sent b → (t.attempts = 0 ∨ n + 1 ≠ 19 → l'.last = b) ∧ (t.attempts = 0 ∨ n + 1 ≠ 19 → l'.isOpen)) ∧ (if n = 0 then ∀ i ∈ t.partners j, L.named s' (l'.runs i) else l'.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((Approvals.pubs (L.core s')).take 1).map fun y => (j, l'.digest, y.2, l'.keys) else []) ++ w.stored
def Waves : Prop := Always fun _ o _ L w s => ∀ c l e m b z, w.links[c]? = some l → l.runBelow = .inr e → l.attempts = 0 → l.sid.length = 64 → m.length < 2 ^ 100 →
  Does o (.online (.sign e [0] m)) (L.core s) (.sent b) z → ∃ y l' s', L.Makes (.sign c (encode [l.sid, counted [0], m, [2]])) (w, s) (some y)
    ({ w with links := w.links ++ [l'] }, s') ∧ L.core s' = z
def Walks : Prop := Rosters ∧ Starts ∧ Replies ∧ Waves
end MoulinHelped.ByteMove.PkWit.R5
