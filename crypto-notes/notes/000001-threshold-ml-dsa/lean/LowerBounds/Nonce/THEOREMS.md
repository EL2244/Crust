# Theorems of this folder

Design or topic: Lower bounds.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Grid

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`readsResponse`](Grid/Main.lean#L4) | [`ReadsResponse`](Grid/Statement.lean#L52) | For a nonce that sums a uniform joint grid of step u and independent pieces uniform on [0, u) from two or more parties, any one of which may be the only honest one, a test whose passing responses z have an exact simulation that reads neither key nor t depends on z alone, if the differences of the shifts c s1 of a fixed challenge c generate all residues modulo u. | 27 |
| [`rateBound`](Grid/Main.lean#L5) | [`RateBound`](Grid/Statement.lean#L57) | For a nonce that sums a uniform joint grid of W / u points and step u and pieces uniform on [0, u) from T >= 2 parties, any one of which may be the only honest one, a test on z with an exact simulation that reads neither key nor t passes with chance at most (min(max(W - (T - 1)(u - 1) - 2 beta, 0), w) / W)^n on n coefficients, if the differences of the shifts c s1 of a fixed challenge c generate all residues modulo u, the shifts reach each integer in [-beta, beta] at each coefficient, and passing responses lie in a window of width w. | 33 |
| [`challengesFit`](Grid/Main.lean#L6) | [`ChallengesFit`](Grid/Statement.lean#L67) | Each challenge of weight 49 is invertible modulo a power of two, and its products with keys in [-4, 4] reach each integer in [-196, 196] at each coefficient. | 30 |
| [`mldsa65`](Grid/Main.lean#L7) | [`Mldsa65`](Grid/Statement.lean#L72) | At ML-DSA-65 and a fixed challenge, for a nonce that sums a uniform joint grid of 2^m points and step 2^(20 - m) and uniform pieces below that step from T parties, any one of which may be the only honest one, a test on z with an exact simulation that reads neither key nor t passes with chance under 0.33 if m is below 11, 12, 13, 14, 15 or 17 at T = 2, 3, 5, 9, 17 or 67, and under 0.05 with two bits fewer, against the stock 0.62. | 43 |
| [`window_meets`](Grid/Witness.lean#L38) | [`Exact`](Grid/Statement.lean#L41) | Witness: for a joint grid with uniform local pieces and shifts of size at most beta, a window on the response has an exact simulation with no key and attains the bound of rateBound. | 32 |
| [`rows_met`](Grid/Witness.lean#L77) |  | Witness: at the numbers of joint bits that Grid.Main.mldsa65 names, a test on z with an exact simulation reaches the pass rate 0.33 or 0.05, so these numbers are the least that suffice. | 36 |
| [`generates_needed`](Grid/Witness.lean#L101) | [`Exact`](Grid/Statement.lean#L41) | Control: with one key, two parties and nonce pieces of one bit, the shifts c s1 do not generate all residues, and a test with an exact simulation reads a piece and not the response alone. | 22 |

## Offset

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`offsetBound`](Offset/Main.lean#L4) | [`OffsetBound`](Offset/Statement.lean#L45) | In a real Gaussian model of one party with a Gaussian key and public offsets that are independent of nonce and key, with density at most K against independent draws, a key-free statistical simulation with small error bounds the pass rate by the price of hiding the shift times the sum of a term for the window, which grows with K, and a tail term. | 106 |
| [`secondBlock`](Offset/Main.lean#L5) | [`SecondBlock`](Offset/Statement.lean#L57) | In a real Gaussian model of ML-DSA-65's second block, with public offsets uniform on the cell, the window gamma2 - beta, a Gaussian key of the stock variance and a key-free statistical simulation of squared Hellinger error 2^-64 (no factor 1/2) for each pass, an attempt passes with chance at most 1/350 at every width of the nonce. | 98 |
| [`met`](Offset/Witness.lean#L59) | [`TestOk`](../Reject/Gauss/Statement.lean#L149) | Witness: on one coefficient with offset 0 and a key part of width 0, a window test meets the premises of offsetBound on the model and passes with chance above 1/2. | 95 |
| [`simulation_needed`](Offset/Witness.lean#L75) | [`TestOk`](../Reject/Gauss/Statement.lean#L149) | Control: on one coefficient with a key part 1,000 times as wide as the nonce, a window test meets all premises of offsetBound but the key-free simulation, and the bound fails. | 82 |

## Pieces

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`twoParts`](Pieces/Main.lean#L6) | [`TwoParts`](Pieces/Statement.lean#L29) | Two measures on (Z/N)^n of mass at most 1 and height at most h add into a box of side W = 2w with mass at most 0.65^(n/4) (W^n h)^(1/2), if 15 w <= N. | 8 |
| [`testShown`](Pieces/Main.lean#L7) | [`TestShown`](Pieces/Statement.lean#L72) | Under a plain classical reduction to the stock signer (t0 public, uniform nonces, L passes) with Q calls to the signer and N to the adversary, a session of a protocol with short keys shows a valid response that passes a test fixed with a fresh message with chance at most the reduction's own bound, taken for an adversary that forges by search, applied to the sum of a strong forger's chance and Q N (b + 1)(kappa + L e), for b coins a move, messages of chance kappa and a test of stock mass e. | 517 |
| [`twoPieces`](Pieces/Main.lean#L15) | [`TwoPieces`](Pieces/Statement.lean#L89) | If the nonce sums two independent pieces and a rest known to both coalitions modulo q, each response lies within 196 of it, each coalition can estimate at level m the mass of boxes under the piece that it lacks, and responses that pass these tests have chance at most B times the stock mass plus eps, an attempt passes the verifier's bound on z with chance at most 2 eps + (8 B / m)((u + 784) / 2^20)^1280 + 0.65^320 (W^1280 m / u^1280)^(1/2) for u <= 34,000 and W = 2^20 + 2u. | 63 |
| [`rows`](Pieces/Main.lean#L16) | [`Rows`](Pieces/Statement.lean#L96) | For a nonce of two independent pieces under the premises of twoPieces, at u = 20,000 and levels m of 2^-7131, 2^-7110, 2^-7067 and 2^-7024, budgets B of 2^32, 2^64, 2^128 and 2^192 give a pass with chance at most 2 eps plus 2^-73, 2^-62, 2^-41 and 2^-19. | 63 |
| [`uniform_pair`](Pieces/Witness.lean#L15) |  | Witness: two pieces uniform on the residues 0 and 1 modulo 15 add into these two residues with chance 3/4. | 4 |
| [`covered_at_rate`](Pieces/Witness.lean#L32) | [`Covered`](Pieces/Statement.lean#L83) | Witness: each attempt with two pieces meets the premises of twoPieces on estimates and domination when eps is its whole pass rate, where the bound says nothing. | 57 |
| [`domination_needed`](Pieces/Witness.lean#L55) |  | Control: with both pieces fixed at zero the masses can be estimated and the attempt always passes, so twoPieces needs domination by the stock mass. | 52 |

## Round

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`stockMass`](Round/Main.lean#L6) | [`StockMass`](Round/Statement.lean#L37) | A uniform stock nonce lies within 196 of a ball round any integer offset with chance at most 2^-151 at radius 245,000 per coefficient, and 2^-148 at 245,815. | 19 |
| [`gaussianMass`](Round/Main.lean#L7) | [`GaussianMass`](Round/Statement.lean#L39) | A discrete Gaussian nonce of any one width round an integer offset allows a response within 196 of it, inside the verifier's bound on z and outside the ball of radius 245,000 per coefficient round the offset, with chance at most 2^-87. | 28 |
| [`radialMass`](Round/Main.lean#L8) | [`RadialMass`](Round/Statement.lean#L41) | A nonce whose mass does not grow with the distance from an integer offset allows a response within 196 of it, inside the verifier's bound on z and outside the ball of radius 245,815 per coefficient round the offset, with chance at most 2^-84. | 18 |
| [`ballShown`](Round/Main.lean#L9) | [`BallShown`](Round/Statement.lean#L45) | Under a plain classical reduction to the stock signer (t0 public, uniform nonces, L passes) with Q calls to the signer and N to the adversary, a session of a protocol with short keys shows a valid response in a ball round an integer offset fixed with a fresh message with chance at most the reduction's own bound, taken for an adversary that forges by search, applied to the sum of a strong forger's chance and Q N (b + 1)(kappa + L e), for b coins a move, messages of chance kappa and a ball of stock mass e. | 520 |
| [`roundNonce`](Round/Main.lean#L17) | [`RoundNonce`](Round/Statement.lean#L73) | If the nonce is a discrete Gaussian of one width, or radial, round an integer offset that the view fixes, each response lies within 196 of it, and responses in the ball of radius 245,000 or 245,815 per coefficient round the offset have chance at most 2^64 times the stock mass plus eps, an attempt passes the verifier's bound on z with chance at most 2^-86 + eps (Gaussian) or 2^-83 + eps (radial). | 54 |
| [`gaussian_radial`](Round/Witness.lean#L13) | [`Radial`](Round/Statement.lean#L34) | Witness: the mass of a discrete Gaussian nonce of one width round an integer offset does not grow with the distance from the offset. | 18 |
| [`radial_needed`](Round/Witness.lean#L21) |  | Control: the stock nonce allows a response inside the verifier's bound on z and outside the ball of radius 245,815 per coefficient round 0 with chance at least 1/4. | 18 |
| [`domination_needed`](Round/Witness.lean#L63) | [`Radial`](Round/Statement.lean#L34) | Control: a nonce fixed at the offset 0 is radial and always passes, so roundNonce needs domination by the stock mass. | 46 |

## Tiles

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`sharedMass`](Tiles/Main.lean#L4) | [`SharedMass`](Tiles/Statement.lean#L37) | For a fixed challenge c, if the measure of the released point x - c s is the same for all keys s in [-4, 4], a test on a uniform point x of a finite set passes with chance at most the share of the points that every key lifts into the set. | 26 |
| [`productTiles`](Tiles/Main.lean#L5) | [`ProductTiles`](Tiles/Statement.lean#L41) | For a challenge c of weight 49, a product of sets of sizes W_i holds at most the product of max(W_i - 392, 0) points z with z + c s in the product for all keys s in [-4, 4]. | 17 |
| [`uniformBox`](Tiles/Main.lean#L6) | [`UniformBox`](Tiles/Statement.lean#L46) | For a fixed challenge of weight 49, a test on a uniform point of a box of side w whose released measure is the same for all keys in [-4, 4] passes with chance at most (1 - 392/w)^m on m coefficients, under 0.385 for 19 bits on 1,280 coefficients. | 30 |
| [`anyTile`](Tiles/Main.lean#L7) | [`AnyTile`](Tiles/Statement.lean#L54) | If each coset of the multiples of a nonzero c holds at most r^m points of a finite set on m coefficients, the points z with z + c s in the set for all keys s in [-4, 4] have a share of at most max(1 - 8/r, 0)^m. | 18 |
| [`window_meets`](Tiles/Witness.lean#L35) | [`KeyFree`](Tiles/Statement.lean#L32) | Witness: for a challenge of weight 49, a window on a cube releases the same measure under all keys in [-4, 4] and attains the bounds of productTiles and uniformBox. | 33 |
| [`any_tile_met`](Tiles/Witness.lean#L53) |  | Witness: under the challenge 1, a box of side r >= 8 attains the bound (1 - 8/r)^m of anyTile. | 13 |
| [`key_free_needed`](Tiles/Witness.lean#L67) |  | Control: for a challenge of weight 49, a test that rejects nothing always passes on a box of side 392, where every point is moved out of the box by some key in [-4, 4]. | 25 |
