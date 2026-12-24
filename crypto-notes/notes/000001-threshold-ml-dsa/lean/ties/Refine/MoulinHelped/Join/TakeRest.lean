import Refine.MoulinHelped.Join.TakeKey
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.Helped.Msg
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick)

set_option maxRecDepth 100000 in
theorem label_audit_ne : label "audit" ≠ label "tie" := by decide

def ridOf (l : Link G) (x : Cut G) : Bytes :=
  if l.n = 0 then List.ofFn (X.fn (.hash (encode (label "rid" :: (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes))))) else l.sid
def dgOf (l : Link G) (x : Cut G) (common : Bytes) : Bytes :=
  List.ofFn (X.fn (.hash (encode (label "view" :: [if l.n = 0 then ridOf X l x else l.digest, common]))))
def auditOf (l : Link G) (x : Cut G) : MoulinHelped.Stream :=
  if l.n = 2 ∧ l.task.attempts ≠ 0 then X.fn (.g (label "audit") (encode [ridOf X l x, x.word])) else 0
abbrev stepped (l : Link G) (x : Cut G) (common : Bytes) : Link G :=
  { l with sid := ridOf X l x, n := l.n + 1, digest := dgOf X l x common }
def keyedW (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : Link G :=
  if l.n + 1 = 1 then linkK (stepped X l x common) x w s else stepped X l x common
def auditW (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : MoulinHelped.Stream :=
  if (keyedW X l x common w s).n = 3 ∧ l.task.attempts ≠ 0 then X.fn (.g (label "audit") (encode [ridOf X l x, x.word])) else 0
def commonW (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : Broadcast G :=
  (keyedW X l x common w s).common x w (auditW X l x common w s) common
def linkW (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : Link G :=
  let l₂ := keyedW X l x common w s
  let nu := if l₂.n = 2 then x.word else l₂.ditherSalt
  let au := if l₂.n = 3 then (l₂.common x w (auditW X l x common w s) common).audited else l₂.audited
  { l₂ with ditherSalt := nu, audited := au, masked := maskedAt l₂.task l₂.attempts l₂.n l₂.masked (l₂.common x w (auditW X l x common w s) common).list }
def safeW (l : Link G) (x : Cut G) (common : Bytes) (s : Safe G) (r : KemState G) : Safe G :=
  if l.n = 0 then safeK k X (stepped X l x common) x s r else s
def commonL (H : Here G) (x : Cut G) (common : Bytes) : Broadcast G :=
  (stepped X H.l x common).common x { pk := fun _ => [] } (auditOf X H.l x) common
def hereL (H : Here G) (x : Cut G) (common : Bytes) (h : Host) : Here G :=
  let H₁ : Here G := { H with l := stepped X H.l x common }
  let H₂ := if H.l.n = 0 then keyedL X H₁ x h else H₁
  let nu := if H.l.n = 1 then x.word else H.l.ditherSalt
  let au := if H.l.n = 2 then (commonL X H x common).audited else H.l.audited
  { H₂ with l := { stepped X H.l x common with ditherSalt := nu, audited := au } }
abbrev lineL (_ : Tables) (_ : Host) (L : Line) (_ : Here G) (_ : Cut G) : Line := L

theorem rest_join (l : Link G) (H : Here G) (common : Bytes) (x : Cut G) (bad : Finset (Party G))
    (κ : MoulinHelped.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β)
    (κ' : ℕ → Cut G → Broadcast G → Finset (Party G) → Here G → Run G γ)
    (w w₁ : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (h : Host) (L : Line)
    (hL : L.past = [] ∧ L.host = h ∧ L.stopped = false) (hS : Same l H.l) (hlong : l.fast = false ∨ l.attempts = 0) :
    (l.n = 0 ∧ ¬ (∀ z ∈ x.ps, k.K.ct z.2) → (∃ more, runW k X ch (wRest k l common κ w x bad) w₁ b f =
        ((none, w₁), (b.1, { b.2.1 with pairs := b.2.1.pairs ++ more }, b.2.2), f)) ∧
      ∃ L', next X (Run.prog (lRest k.K common κ' H x bad) H) L = .done (.error .malformed) L') ∧
    (¬ (l.n = 0 ∧ ¬ (∀ z ∈ x.ps, k.K.ct z.2)) →
      runW k X ch (wRest k l common κ w x bad) w₁ b f =
        runW k X ch (κ l.task (linkW X l x common w b.2.1) x (commonW X l x common w b.2.1) bad) w₁
          (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f ∧
      next X (Run.prog (lRest k.K common κ' H x bad) H) L =
        next X (Run.prog (κ' l.n x (commonL X H x common) bad (hereL X H x common h)) H) L) := by
  have hrid : runW k X ch (if l.n = 0 then Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) else pure l.sid) w₁ b f =
      ((some (ridOf X l x), w₁), b, f) := by
    unfold ridOf; split_ifs
    · unfold Hash; erw [runW_sec, safeAt_hash]
    · rfl
  have hdg : runW k X ch (Hash "view" [if l.n = 0 then ridOf X l x else l.digest, common]) w₁ b f =
      ((some (dgOf X l x common), w₁), b, f) := by
    unfold Hash; erw [runW_sec, safeAt_hash]; rfl
  have hridL : EndsP X (if H.l.n = 0 then hashAt "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else pure H.l.sid)
      L (.ok (ridOf X H.l x)) L := by
    unfold ridOf; split_ifs
    · exact endsP_map (endsP_query (ends_fn _ _)) _
    · exact endsP_pure _ _
  have hdgL : EndsP X (hashAt "view" [if H.l.n = 0 then ridOf X H.l x else H.l.digest, common]) L (.ok (dgOf X H.l x common)) L :=
    endsP_map (endsP_query (ends_fn _ _)) _
  have h0' : l.n = 0 → H.l.n = 0 := fun h => by rw [← hS.n]; exact h
  unfold wRest lRest
  rw [facts_long hlong]
  simp only [show ∀ g : Option Bytes → W G β, pure none >>= g = g none from fun _ => pure_bind ..]
  dsimp only [viewed, marked]
  constructor
  · rintro ⟨h0, hn⟩
    rw [if_pos h0]
    rw [runW_bind, show runW k X ch (Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes)) w₁ b f =
      ((some (ridOf X l x), w₁), b, f) by rw [← hrid, if_pos h0]]
    dsimp only
    rw [runW_bind, hdg]; dsimp only
    rw [if_pos (by omega)]
    obtain ⟨more, hm⟩ := (runW_keyed k X ch (stepped X l x common) x w w₁ b f).2 hn
    obtain ⟨L', hL'⟩ := (keyed_ends X k.K { H with l := stepped X H.l x common } x h L hL).2 hn
    refine ⟨⟨more, ?_⟩, ⟨L', ?_⟩⟩
    · rw [runW_bind, hm]
    · rw [next_run_bind_ok X (endsR_lift hridL), next_run_bind_ok X (endsR_lift hdgL)]
      exact next_run_bind_err X (endsR_lift_err (by rw [if_pos (h0' h0)]; exact hL'))
  · intro hok
    by_cases h0 : l.n = 0
    · have hall : ∀ z ∈ x.ps, k.K.ct z.2 := by
        by_contra hc; exact hok ⟨h0, hc⟩
      rw [if_pos h0]
      rw [runW_bind, show runW k X ch (Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes)) w₁ b f =
        ((some (ridOf X l x), w₁), b, f) by rw [← hrid, if_pos h0]]
      dsimp only
      rw [runW_bind, hdg]; dsimp only
      rw [if_pos (by omega)]
      rw [runW_bind, (runW_keyed k X ch _ x w w₁ b f).1 hall]; dsimp only
      have hk1 : keyedW X l x common w b.2.1 = linkK (stepped X l x common) x w b.2.1 := if_pos (by omega)
      have ha : ¬ ((linkK (stepped X l x common) x w b.2.1).n = 3 ∧ l.task.attempts ≠ 0) := fun ha => by
        have h3 : l.n + 1 = 3 := ha.1; omega
      constructor
      · rw [if_neg ha]
        · rw [runW_bind, runW_pure]; dsimp only
          have ha' : auditW X l x common w b.2.1 = 0 := by unfold auditW; rw [hk1, if_neg ha]
          unfold linkW commonW safeW maskedAt
          rw [hk1, ha', if_pos h0]
      · rw [next_run_bind_ok X (endsR_lift hridL), next_run_bind_ok X (endsR_lift hdgL)]
        rw [next_run_bind_ok X (endsR_lift (by rw [if_pos (h0' h0)]; exact (keyed_ends X k.K _ x h L hL).1 hall))]
        have hA : ¬ (H.l.n = 2 ∧ H.l.task.attempts ≠ 0) := fun h2 => by rw [h0' h0] at h2; exact absurd h2.1 (by decide)
        rw [next_run_bind_ok X (endsR_lift (by rw [if_neg hA]; exact endsP_pure (X := X) (0 : MoulinHelped.Stream) _))]
        have hA' : auditOf X H.l x = 0 := if_neg hA
        unfold hereL commonL
        rw [hA']
        simp only [if_pos (h0' h0)]
        rw [hS.n]
    · have h0L : ¬ H.l.n = 0 := fun h => h0 (by rw [hS.n]; exact h)
      have hr : ridOf X l x = l.sid := if_neg h0
      have hdgB : runW k X ch (Hash "view" [l.digest, common]) w₁ b f = ((some (dgOf X l x common), w₁), b, f) := by
        unfold Hash dgOf; erw [runW_sec, safeAt_hash]; rw [if_neg h0]
      have hk1 : keyedW X l x common w b.2.1 = stepped X l x common := if_neg (by omega)
      simp only [if_neg h0]
      rw [runW_bind, runW_pure]; dsimp only
      rw [runW_bind, hdgB]; dsimp only
      rw [if_neg (show ¬ (l.n + 1 = 1) by omega), runW_bind, runW_pure]; dsimp only
      rw [next_run_bind_ok X (endsR_lift hridL), next_run_bind_ok X (endsR_lift hdgL)]
      rw [next_run_bind_ok X (endsR_lift (by rw [if_neg h0L]; exact endsP_pure _ _))]
      by_cases ha : l.n + 1 = 3 ∧ l.task.attempts ≠ 0
      · have hA : H.l.n = 2 ∧ H.l.task.attempts ≠ 0 := ⟨by rw [← hS.n]; omega, by rw [← hS.t]; exact ha.2⟩
        have hA' : auditOf X H.l x = X.fn (.g (label "audit") (encode [ridOf X H.l x, x.word])) := if_pos hA
        have haW : auditW X l x common w b.2.1 = X.fn (.g (label "audit") (encode [ridOf X l x, x.word])) := by
          unfold auditW; rw [hk1]; exact if_pos ha
        constructor
        · rw [if_pos ha, runW_bind]
          erw [runW_sec, safeAt_ask]; dsimp only
          unfold linkW commonW safeW maskedAt
          rw [haW, hk1, if_neg h0]
          dsimp only [stepped]
          rw [hr]
        · rw [next_run_bind_ok X (endsR_lift (by rw [if_pos hA]; exact endsP_query (ends_fn _ _)))]
          unfold hereL commonL
          rw [hA', call_g X _ label_audit_ne]
          simp only [if_neg h0L]
          rw [hS.n]
      · have hA : ¬ (H.l.n = 2 ∧ H.l.task.attempts ≠ 0) := fun h2 => ha ⟨by rw [hS.n]; omega, by rw [hS.t]; exact h2.2⟩
        have hA' : auditOf X H.l x = 0 := if_neg hA
        have haW : auditW X l x common w b.2.1 = 0 := by unfold auditW; rw [hk1]; exact if_neg ha
        constructor
        · rw [if_neg ha, runW_bind, runW_pure]; dsimp only
          unfold linkW commonW safeW maskedAt
          rw [haW, hk1, if_neg h0]
          dsimp only [stepped]
          rw [hr]
        · rw [next_run_bind_ok X (endsR_lift (by rw [if_neg hA]; exact endsP_pure (X := X) (0 : MoulinHelped.Stream) _))]
          unfold hereL commonL
          rw [hA']
          simp only [if_neg h0L]
          rw [hS.n]
end Refine.Helped
