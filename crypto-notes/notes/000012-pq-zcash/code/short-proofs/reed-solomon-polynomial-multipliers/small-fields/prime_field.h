// small prime-field linear algebra
#pragma once
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <random>
#include <string>
#include <cmath>
using namespace std;
typedef vector<int> V; typedef vector<V> M;
// ends the program with its usage line if the arguments are missing or outside what the arrays hold
static void need(bool ok,const char*usage){if(!ok){fprintf(stderr,"usage: %s\n",usage);exit(1);}}
static int q; static int INV[4096];
// whether q^n words of n symbols can be numbered in a long
static bool countable(double n){return n>=1&&pow(q,n)<9e18;}
static void setq(int x){need(x>=2&&x<=4096,"q is a prime below 4096");q=x; for(int a=1;a<q;a++)for(int b=1;b<q;b++)if(a*b%q==1)INV[a]=b;}
static inline int md(long x){x%=q; return x<0?x+q:x;}
// row-reduce in place, return rank; piv = pivot columns
static int rref(M&a,V*piv=nullptr){int R=a.size(); if(!R)return 0; int C=a[0].size(),r=0;
 for(int c=0;c<C&&r<R;c++){int p=-1;for(int i=r;i<R;i++)if(a[i][c]){p=i;break;} if(p<0)continue; swap(a[p],a[r]);
  int iv=INV[a[r][c]]; for(int j=c;j<C;j++)a[r][j]=a[r][j]*iv%q;
  for(int i=0;i<R;i++)if(i!=r&&a[i][c]){int f=q-a[i][c];for(int j=c;j<C;j++)a[i][j]=(a[i][j]+f*a[r][j])%q;}
  if(piv)piv->push_back(c); r++;} return r;}
static int rankOf(M a){return rref(a);}
// basis of {x : a x = 0}, C = number of columns
static M kernel(M a,int C){V piv; int r=rref(a,&piv); vector<char>isp(C,0); for(int c:piv)isp[c]=1; M k;
 for(int f=0;f<C;f++)if(!isp[f]){V x(C,0);x[f]=1;for(int i=0;i<r;i++)x[piv[i]]=md(-a[i][f]);k.push_back(x);} return k;}
static double binom(int n,int k){if(k<0||k>n)return 0;double r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return round(r);}
static V pmul(const V&a,const V&b){V c(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)c[i+j]=(c[i+j]+a[i]*b[j])%q;return c;}
static int pev(const V&a,int x){long r=0;for(int i=a.size()-1;i>=0;i--)r=(r*x+a[i])%q;return r;}
// basis of K[X]_{<e}: "mono", or nodes (node q means infinity)
static M basisOf(int e,const V&nodes){M b; if(nodes.empty()){for(int j=0;j<e;j++){V x(e,0);x[j]=1;b.push_back(x);}return b;}
 for(int j=0;j<e;j++){V p={1};for(int i=0;i<e;i++)if(i!=j&&nodes[i]!=q)p=pmul(p,V{md(-nodes[i]),1});p.resize(e,0);b.push_back(p);}return b;}
