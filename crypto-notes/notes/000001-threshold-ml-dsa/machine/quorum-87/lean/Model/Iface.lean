import Model.Skel.First
import Model.Sign.Gauss
import Model.Sign.CircNoise
import Model.Sign.Block
import Model.Sign.Accept
import Model.Sign.Lift
import Model.Sign.Bounds
import Model.Sign.Assemble
namespace E2E
open Skel Sig Lean.Grind
open Sig.Assemble (Rq coef ofInts matVec)

/-- n independent draws from d. -/
def draws {α : Type} (d : Dist α) (a₀ : α) (n : Nat) : Dist (Nat → α) := prodF (fun _ => d) (fun _ => a₀) (List.range n)
/-- Uniform on 0, …, n − 1. -/
def unifNat (n : Nat) : Dist Nat := Dist.unif (List.range n)
def fairBit : Dist Bool := Dist.unif [false, true]

/-- The table M_k of Gauss (entry k ≥ 1), specs/moulin-signing.md, section 2.1. Entry 0 is not read. -/
def Mlist : List Nat := [
  10284319957563350921408409634529692420, 10254850323457156143422119994116484471, 10166947123888609320431606395877591969,
  10022113031477703254980036842123656702, 9822804957630140070421410945720869162, 9572364723943624685123032427565552252,
  9274925869607311697408631764078536488, 8935300225553129083316134636015125134, 8558848601886537249350434829778818409,
  8151340437284912889086052027981386359, 7718807528280930755942682690343015136, 7267396986949883542471002186357848812,
  6803228375315511097203889212315821532, 6332259554109787835013169023789520309, 5860165193409452754324176767053452892,
  5392231162451351891333376672940110707, 4933267190363147583795230031628112739, 4487539315796465086574152705199316286,
  4058722768069509096180305738844923835, 3649875088603362540055255554298622309, 3263428546659435409250630683557892454,
  2901200257669050121164736497170075329, 2564417897190850662576759261549255637, 2253758531048394248374840479052580361,
  1969397855866785050432167973048482028, 1711067059206859141231770682960511420, 1478114552908806067934927904418170323,
  1269569989676806487265245013793569272, 1084208220064377254016916651142449009, 920611161410821576922291454894393165,
  777225907981923650367784465047592960, 652417789588364021854859228112237533, 544517463457408372289898546990454772,
  451861483337345136395905475538582539, 372826116570558077172819027925955179, 305854463921495251164681187810104577,
  249477171898715444625302738132101648, 202327210379852004662247246371729874, 163149319911483862047064660102876482,
  130804816087345026190219939313630251, 104272477853666074227769454374029861, 82646248729299911657028036124911251,
  65130451771891263217308208616054050, 51033167878652532901284263559402851, 39758359644726279543117529705799916,
  30797245890732976119456142545047602, 23719350668374820094108259061176818, 18163569653156370226761411783847223,
  13829519920101355559433053798848344, 10469368766499877501820396639250297, 7880275177333368880684914862389246,
  5897524607760441340981452821861351, 4388394204000150027214347316495083, 3246751101468817947523040440276536,
  2388360351313880212779303420547467, 1746860408685898650892024957971382, 1270351906370526956018967039577289,
  918538529092160928376049658687949, 660356116690952718121824414886585, 472026656013356763725957897563887,
  335476680288083365513433079165002, 237064018386997778869903453869029, 166562196451557196767086291735497,
  116357593177667621150045968196083, 80820310059310074530577949630766, 55815367388570917087859896479375,
  38326093592525444764834147683725, 26166330139439743167214955365232, 17762274195411121246912943067532,
  11988416313972185100140182424533, 8045120524507569580248050216951, 5367978726054503483740573060363,
  3561201191171786715919915598929, 2349036292068241675576231703026, 1540601923757045275764734155695,
  1004612639053560163749792192868, 651349872192874864187415117783, 419891921813808071583828079953,
  269133772649619562747003923088, 171516684011491963626851401398, 108680602366129917114435646148,
  68470767283283549946498750731, 42890967715033118635473764945, 26713696529450798607610302431,
  16542823025824626663456727577, 10185743888703795744638454443, 6235673579827187606575671945,
  3795609164886760126324939000, 2297138035718509380112241234, 1382293264253095263381242435,
  827029085359343182918224320, 491981607844739372628491038, 290994274673765508176227982,
  171130537245764139747102727, 100064049841315948130033837, 58174964994978847955136251,
  33628049500799395574663255, 19327457104608001609496467, 11044733743452111388124701,
  6275426915328424404931372, 3545184109785014150068619, 1991323434360544758459711,
  1112121682101972561914856, 617547408835065771610643, 340954001946948052036650,
  187166782012985346648317, 102157262662512133354869, 55439233079145642040882,
  29913874887906700760241, 16048543534584031589152, 8560636747512950410662,
  4540294316265715562628, 2394249667591059011072, 1255342863849612183827,
  654429357004893565783, 339211588531519499133, 174817973254584977823,
  89579570090092664089, 45639340422457907027, 23119436124171961546,
  11644547275190404572, 5831435439502028018, 2903593583280373334,
  1437486175552361598, 707585652265135509, 346307464096605099,
  168520282639466559, 81536111930753033, 39224309778336829,
  18761524064901078, 8922538118476523, 4219064860267897,
  1983588055456259, 927244486457764, 430967506894842,
  199160078103637, 91509786273137, 41806160811718,
  18989805876566, 8576463747855, 3851265683490,
  1719515900885, 763337160740, 336925674766,
  147862927715, 64519647794, 27991886434,
  12074797041, 5178869940, 2208501313,
  936413814, 394771193, 165474314,
  68964123, 28577441, 11774187]
def gaussM (k : Nat) : Nat := Mlist.getD k 0

theorem gauss_ends : tail gaussM 1 = 164999023481687556270983098898619259518 ∧ tail gaussM 155 = 11774187 := by
  decide +kernel

/-- Gauss on 16 uniform bytes, read as an integer below 2^128. -/
def gaussLaw : Dist Int := (unifNat (2 ^ 128)).map (gauss gaussM)
/-- The dither (n_0, a) of a rounding party (specs/moulin-majority.md, section 7.2) for the coefficient at place n: first part below 1280. -/
def ditherPar (f n : Nat) : Nat × Nat :=
  if n < 1280 then ruleDither 20 (715 * 2 ^ 44) f else ruleDither 19 (925 * 2 ^ 41) f
/-- Chain(n_0; a) on the draws G 0, …, G n_0. -/
def ditherOf (f n : Nat) (G : Nat → Int) : Int := chainVal (ditherPar f n).1 (ditherPar f n).2 G
def ditherLaw (f n : Nat) : Dist Int := (draws gaussLaw 0 ((ditherPar f n).1 + 1)).map (ditherOf f n)
/-- The sum of the dithers of f + 1 rounding parties, one coefficient, and the vector of 2,816 coefficients. -/
def sumDither (f n : Nat) : Dist Int := (draws (ditherLaw f n) 0 (f + 1)).map (sumTo (f + 1))
def eLaw (f : Nat) : Dist (Nat → Int) := prodF (sumDither f) (fun _ => 0) (List.range 2816)
/-- Chain(13), the wide integers of a conversion. -/
def wideLaw : Dist Int := (draws gaussLaw 0 13).map (chainVal 13 0)

def sgn (b : Bool) : Int := if b then 1 else -1
def bitI (b : Bool) : Int := if b then 1 else 0
/-- Block (specs/moulin-signing.md, section 4.1), on 22 · 11264 bits: bit 11264 r + j is run r of coordinate j
(specs/moulin-majority-bytes.md, section 6.2). -/
def blockOf (b : Nat → Bool) (j : Nat) : Int :=
  xBlock (fun j => sgn (b (11264 * 21 + j)))
    (fun l => en (fun r => sgn (b (11264 * r + l))) (nbOf fun e => bitI (b (11264 * (14 + e) + l)))) j
def blockLaw : Dist (Nat → Int) := (draws fairBit false (22 * 11264)).map fun b j => if j < 11264 then blockOf b j else 0
/-- The noise E of specs/moulin-signing.md, section 5.1, on 676 bits. -/
def noiseLaw : Dist Nat := (draws fairBit false 676).map fun b => Circ.noiseE (Circ.attU b) (Circ.attV b)

/-- The lift Λ of the coefficient at place n (specs/moulin-signing.md, section 2, Table 2, small). -/
def lam (n : Nat) : Int := if n < 1280 then 196608 else 49152
/-- A flat vector as polynomials. -/
def polys (v : Nat → Int) (i : Nat) : NP Int := NP.ofCoeffs fun j => v (256 * i + j)
def polysQ (v : Nat → Int) (i : Nat) : Rq := ofInts fun j => v (256 * i + j)
/-- Ā v = A v_1 + v_2, row i. -/
def abar (A : Nat → Nat → Rq) (v : Nat → Rq) (i : Nat) : Rq := matVec A v i + v (7 + i)

/-- One attempt with nonce x and challenge c: v uniform, r = v − 6σ²θ − E, the accept bit, and on b = 1 the integer vector
Z = qΛx + P c s + e, which fixes the residue, the response and the commitment once x^kn is known. -/
def core1 (s : Nat → NP Int) (f : Nat) (c : NP Int) (x : Nat → Int) : Dist (Nat × Option (Nat → Int)) :=
  noiseLaw.bind fun E => (unifNat 𝐏ₙ).bind fun v => (eLaw f).map fun e =>
    (v, if Accept.acceptBit small v (((v : Int) - sixSigmaTheta (part 5 20) c (polys x) s - E) % 𝐏) = 1 then
      some fun n => if n < 2816 then 𝐪 * lam n * x n + 𝐏 * (c * s (n / 256)).coeff (n % 256) + e n else 0
    else none)
/-- The four attempts of one block, attempt j on the coordinates from 2816 j on (specs/moulin-signing.md, section 4.1). -/
def coreLaw (s : Nat → NP Int) (f : Nat) (c : Nat → NP Int) : Dist (Nat → Nat × Option (Nat → Int)) :=
  blockLaw.bind fun x => prodF (fun j => core1 s f (c j) fun n => x (2816 * j + n)) (fun _ => (0, none)) (List.range 4)
/-- A challenge that Pick can return. -/
def Passing (c : NP Int) : Prop := (∃ n : Int, n ≤ 49 ∧ IsChallenge n c) ∧ Filter c

/-- The rejection theorem for one block (condition 2 of specs/moulin-signing.md, section 2), worst case over keys and challenges. -/
def BlockLemma (b : Nat) (δ R : Rat) (sim : Nat → (Nat → NP Int) → Dist (Nat → Nat × Option (Nat → Int))) : Prop :=
  ∀ s, InRange 4 4 s → KeyTest small 16 s → ∀ f, 1 ≤ f → f ≤ 63 → ∀ c : Nat → NP Int, (∀ j, j < 4 → Passing (c j)) →
    ∃ cut, Close δ (coreLaw s f c) cut ∧ RenyiLe b cut (sim f c) R

abbrev Mat := Nat → Nat → Rq
/-- The matrix with the 56 · 256 coefficients v, entry (r, l) from place 256 (7 r + l) on. -/
def matOf (v : Nat → Nat) : Mat := fun r l => ofInts fun j => v (256 * (7 * r + l) + j)
def matLaw : Dist Mat := (draws (unifNat 𝐪ₙ) 0 (56 * 256)).map matOf
/-- The residues of Lift and w = Ā ȳ for the share X and a dither e. -/
def liftView (A : Mat) (X e : Nat → Int) : (Nat → Int) × (Nat → Int) :=
  (fun n => if n < 2816 then Lift.residue (lam n) (X n) (e n) else 0,
   fun m => if m < 1536 then coef (abar A (polysQ fun n => Lift.Round (lam n) (X n) (e n)) (m / 256)) (m % 256) else 0)
/-- Uniform centred residues modulo P and a uniform vector modulo q. -/
def flatView : Dist ((Nat → Int) × (Nat → Int)) :=
  (draws (unifNat 𝐏ₙ) 0 2816).bind fun r => (draws (unifNat 𝐪ₙ) 0 1536).map fun w =>
    (fun n => if n < 2816 then cmod (r n) 𝐏 else 0, fun m => if m < 1536 then (w m : Int) else 0)

/-- Condition 5 of specs/moulin-signing.md, section 2, read on the whole dither. -/
def Smoothing (δA F₀ : Rat) (bad : Mat → Bool) : Prop :=
  matLaw.Pr bad ≤ δA ∧ ∀ A, bad A = false → ∀ f, 1 ≤ f → f ≤ 63 → ∀ X : Nat → Int,
    Dom F₀ ((eLaw f).map (liftView A X)) flatView

def conv1 (s₁ : Nat → Int) : Dist (Nat → Int) := (draws wideLaw 0 1280).map fun w n => if n < 1280 then s₁ n - w n else 0
def conv2 (y : Nat → Int) : Dist (Nat → Int) := (draws wideLaw 0 21).map fun w n => if n < 21 then y n + w n else 0

/-- The wide masks hide s_1 (specs/moulin-signing.md, section 8, step 2), for worst-case weights: |⟨cw_j, s_1⟩| ≤ 128 · 4 · 1280. -/
def ConvertLemma (b : Nat) (δ₁ δ₂ R₁ R₂ : Rat) (simW simB : Dist (Nat → Int)) : Prop :=
  (∀ s₁ : Nat → Int, (∀ n, n < 1280 → -4 ≤ s₁ n ∧ s₁ n ≤ 4) → ∃ cut, Close δ₁ (conv1 s₁) cut ∧ RenyiLe b cut simW R₁) ∧
  ∀ y : Nat → Int, (∀ n, n < 21 → -655360 ≤ y n ∧ y n ≤ 655360) → ∃ cut, Close δ₂ (conv2 y) cut ∧ RenyiLe b cut simB R₂

end E2E
